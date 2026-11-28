CXX      ?= g++
CXXFLAGS ?= -O3 -march=native -DNDEBUG -std=c++17 -Wall -Wextra -Wno-unused-parameter
INCLUDES  = -I.

all: dpll run_tests

dpll: main.cpp formula.hpp stats.hpp solver.hpp
	$(CXX) $(CXXFLAGS) $(INCLUDES) -o $@ main.cpp

run_tests: test_suite.cpp formula.hpp stats.hpp solver.hpp
	$(CXX) -O2 -march=native -std=c++17 -Wall -Wextra -Wno-unused-parameter -I. -o $@ test_suite.cpp

# Отладочная сборка с санитайзерами — для локализации багов
debug: CXXFLAGS = -O1 -g -std=c++17 -fsanitize=address,undefined -fno-omit-frame-pointer
debug: clean dpll run_tests

clean:
	rm -f dpll run_tests *.o

.PHONY: all debug clean