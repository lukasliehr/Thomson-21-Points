CXX ?= g++
CXXFLAGS ?= -O3 -march=native -ffast-math

nt.so: nt.cpp
	$(CXX) $(CXXFLAGS) -std=c++17 -Wall -Wextra -shared -fPIC $< -o $@
