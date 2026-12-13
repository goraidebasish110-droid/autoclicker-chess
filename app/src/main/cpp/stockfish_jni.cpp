#include <jni.h>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <deque>

#include "bitboard.h"
#include "endgame.h"
#include "misc.h"
#include "position.h"
#include "search.h"
#include "thread.h"
#include "tt.h"
#include "uci.h"
#include "syzygy/tbprobe.h"

namespace PSQT {
    void init();
}

namespace {
    std::mutex g_sfMutex;
    bool g_initialized = false;

    void initEngineLocked() {
        if (g_initialized) return;
        UCI::init(Options);
        PSQT::init();
        Bitboards::init();
        Position::init();
        Bitbases::init();
        Endgames::init();
        Threads.set(Options["Threads"]);
        Search::clear();
        if (Options.count("Threads")) Options["Threads"] = std::string("2");
        if (Options.count("Hash")) Options["Hash"] = std::string("32");
        if (Options.count("MultiPV")) Options["MultiPV"] = std::string("3");
        if (Options.count("Skill Level")) Options["Skill Level"] = std::string("20");
        if (Options.count("UCI_LimitStrength")) Options["UCI_LimitStrength"] = std::string("false");
        g_initialized = true;
    }

    struct CoutRedirectGuard {
        std::streambuf* oldBuf;
        explicit CoutRedirectGuard(std::ostream& capture) : oldBuf(std::cout.rdbuf(capture.rdbuf())) {}
        ~CoutRedirectGuard() { std::cout.rdbuf(oldBuf); }
    };
}

extern "C" {

JNIEXPORT jboolean JNICALL
Java_com_autobot_chesshelper_ChessEngine_nativeInit(JNIEnv* env, jobject thiz) {
    (void)env;
    (void)thiz;
    std::lock_guard<std::mutex> lock(g_sfMutex);
    initEngineLocked();
    return JNI_TRUE;
}

JNIEXPORT void JNICALL
Java_com_autobot_chesshelper_ChessEngine_nativeSetSkillLevel(JNIEnv* env, jobject thiz, jint level) {
    (void)env;
    (void)thiz;
    std::lock_guard<std::mutex> lock(g_sfMutex);
    if (!g_initialized) initEngineLocked();
    int clamped = level < 0 ? 0 : (level > 20 ? 20 : level);
    if (Options.count("Skill Level")) Options["Skill Level"] = std::to_string(clamped);
    if (Options.count("UCI_LimitStrength")) Options["UCI_LimitStrength"] = std::string("false");
}

JNIEXPORT jstring JNICALL
Java_com_autobot_chesshelper_ChessEngine_nativeSearchFen(
        JNIEnv* env, jobject thiz, jstring fenStr, jint depth, jlong movetimeMs, jstring searchMovesStr) {
    (void)thiz;
    if (fenStr == nullptr) return nullptr;

    const char* fenChars = env->GetStringUTFChars(fenStr, nullptr);
    if (fenChars == nullptr) return nullptr;
    std::string fen(fenChars);
    env->ReleaseStringUTFChars(fenStr, fenChars);

    std::string searchMoves;
    if (searchMovesStr != nullptr) {
        const char* smChars = env->GetStringUTFChars(searchMovesStr, nullptr);
        if (smChars != nullptr) {
            searchMoves.assign(smChars);
            env->ReleaseStringUTFChars(searchMovesStr, smChars);
        }
    }

    std::lock_guard<std::mutex> lock(g_sfMutex);
    if (!g_initialized) initEngineLocked();

    std::ostringstream outBuf;
    {
        CoutRedirectGuard guard(outBuf);

        Position pos;
        StateListPtr states(new std::deque<StateInfo>(1));
        pos.set(fen, Options["UCI_Chess960"], &states->back(), Threads.main());

        Search::LimitsType limits;
        limits.startTime = now();
        if (depth > 0) limits.depth = static_cast<int>(depth);
        if (movetimeMs > 0) limits.movetime = static_cast<TimePoint>(movetimeMs);

        if (!searchMoves.empty()) {
            std::istringstream smStream(searchMoves);
            std::string tok;
            while (smStream >> tok) {
                Move m = UCI::to_move(pos, tok);
                if (m != MOVE_NONE) {
                    limits.searchmoves.push_back(m);
                }
            }
        }

        Threads.start_thinking(pos, states, limits, false);
        Threads.main()->wait_for_search_finished();
    }

    return env->NewStringUTF(outBuf.str().c_str());
}

} // extern "C"
