module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0048
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0049
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0050
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0051

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a1920 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1921 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1922 ⟨a1921, a1920, trivial⟩

theorem a1923 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1923 ⟨trivial, a1922, trivial⟩

theorem a1924 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1924 ⟨trivial, trivial, trivial⟩

theorem a1925 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1925 ⟨trivial, trivial, trivial, trivial⟩

theorem a1926 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1926 ⟨trivial, a1925, trivial⟩

theorem a1927 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0048.g1927 ⟨trivial, a1926, trivial, trivial, trivial, trivial, a1924, trivial⟩

theorem a1928 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0048.g1928 ⟨a1927, a1923, trivial, trivial⟩

theorem a1929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0048.g1930 ⟨trivial, trivial, trivial, trivial, a1929, trivial⟩

theorem a1931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1931 ⟨a1930, a1928, trivial⟩

theorem a1932 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1932 ⟨trivial, trivial, trivial, trivial⟩

theorem a1933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1933 ⟨trivial, trivial, trivial⟩

theorem a1934 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1934 ⟨trivial, a1933, trivial⟩

theorem a1935 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1936 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0048.g1936 ⟨a1935, a1934, trivial, trivial⟩

theorem a1937 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1937 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1938 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1938 ⟨a1937, a1936, trivial⟩

theorem a1939 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1939 ⟨trivial, a1938, trivial⟩

theorem a1940 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1941 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0048.g1941 ⟨trivial, trivial, a1940, trivial⟩

theorem a1942 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1943 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0048.g1943 ⟨trivial, trivial, a1942, trivial⟩

theorem a1944 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1944 ⟨trivial, a1943, trivial⟩

theorem a1945 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0048.g1945 ⟨trivial, a1944, trivial, trivial, trivial, trivial, trivial, a1941, trivial⟩

theorem a1946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0048.g1946 ⟨a1945, a1939, a1932, trivial, trivial, a1931, trivial⟩

theorem a1947 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0048.g1947 ⟨a1946, trivial, trivial⟩

theorem a1948 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0048.g1948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1949 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0048.g1949 ⟨a1948, trivial, trivial⟩

theorem a1950 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1950 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1951 ⟨a1950, a1949, trivial⟩

theorem a1952 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1952 ⟨trivial, a1951, trivial⟩

theorem a1953 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1953 ⟨trivial, trivial, trivial, trivial⟩

theorem a1954 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1954 ⟨trivial, a1953, trivial⟩

theorem a1955 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0048.g1955 ⟨trivial, a1954, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1956 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0048.g1956 ⟨a1955, a1952, trivial, trivial⟩

theorem a1957 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1958 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0048.g1958 ⟨a1957, trivial, trivial⟩

theorem a1959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1959 ⟨trivial, a1958, trivial⟩

theorem a1960 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1960 ⟨trivial, a1959, trivial⟩

theorem a1961 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0049.g1961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1962 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0049.g1962 ⟨a1961, a1960, trivial, trivial⟩

theorem a1963 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1963 ⟨trivial, a1962, trivial⟩

theorem a1964 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1965 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1966 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1966 ⟨trivial, a1965, trivial⟩

theorem a1967 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0049.g1967 ⟨trivial, a1966, trivial, trivial, trivial, trivial, trivial, a1964, trivial⟩

theorem a1968 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0049.g1968 ⟨a1967, a1963, trivial, trivial, trivial, a1956, trivial⟩

theorem a1969 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0049.g1969 ⟨a1968, trivial, a1947, trivial⟩

theorem a1970 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1970 ⟨trivial, trivial, trivial, trivial⟩

theorem a1971 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0049.g1971 ⟨a1970, trivial, trivial⟩

theorem a1972 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1972 ⟨trivial, trivial, trivial, trivial⟩

theorem a1973 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0049.g1973 ⟨a1972, a1971, trivial⟩

theorem a1974 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1974 ⟨trivial, trivial, trivial⟩

theorem a1975 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1976 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0049.g1976 ⟨a1975, trivial, trivial, trivial, a1974, trivial⟩

theorem a1977 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0049.g1977 ⟨a1976, trivial, trivial, trivial⟩

theorem a1978 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1978 ⟨trivial, trivial, trivial⟩

theorem a1979 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1979 ⟨trivial, a1978, trivial⟩

theorem a1980 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0049.g1980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0049.g1981 ⟨a1980, a1979, trivial, trivial, trivial⟩

theorem a1982 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1983 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1983 ⟨trivial, a1982, trivial⟩

theorem a1984 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0049.g1984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1985 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0049.g1985 ⟨a1984, a1983, trivial, trivial, a1981, trivial⟩

theorem a1986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0049.g1986 ⟨a1985, a1977, trivial⟩

theorem a1987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1987 ⟨trivial, a1986, trivial⟩

theorem a1988 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1988 ⟨trivial, trivial, trivial⟩

theorem a1989 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1989 ⟨trivial, a1988, trivial⟩

theorem a1990 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0049.g1990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1991 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0049.g1991 ⟨a1990, a1989, trivial, trivial, trivial⟩

theorem a1992 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1993 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0049.g1993 ⟨trivial, trivial, trivial, trivial, trivial, a1992, trivial⟩

theorem a1994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0049.g1994 ⟨a1993, a1991, trivial⟩

theorem a1995 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0049.g1995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1996 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0049.g1996 ⟨a1995, trivial, trivial, trivial, trivial⟩

theorem a1997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1998 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1998 ⟨trivial, a1997, trivial⟩

theorem a1999 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0049.g1999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2000 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0050.g2000 ⟨a1999, a1998, a1996, trivial⟩

theorem a2001 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2001 ⟨trivial, a2000, trivial⟩

theorem a2002 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0050.g2002 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2003 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0050.g2003 ⟨trivial, trivial, a2002, trivial⟩

theorem a2004 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0050.g2004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2005 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2005 ⟨trivial, a2004, trivial⟩

theorem a2006 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0050.g2006 ⟨trivial, a2005, trivial, trivial, trivial, trivial, a2003, trivial⟩

theorem a2007 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0050.g2007 ⟨a2006, a2001, trivial, trivial, trivial, a1994, trivial⟩

theorem a2008 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0050.g2008 ⟨a2007, a1987, trivial, trivial⟩

theorem a2009 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2010 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0050.g2010 ⟨a2009, trivial, trivial, trivial⟩

theorem a2011 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2012 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2012 ⟨a2011, a2010, trivial⟩

theorem a2013 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2013 ⟨trivial, a2012, trivial⟩

theorem a2014 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2014 ⟨trivial, trivial, trivial, trivial⟩

theorem a2015 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2015 ⟨trivial, trivial, trivial, trivial⟩

theorem a2016 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2016 ⟨trivial, a2015, trivial⟩

theorem a2017 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0050.g2017 ⟨trivial, a2016, trivial, trivial, trivial, trivial, trivial, a2014, trivial⟩

theorem a2018 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0050.g2018 ⟨a2017, a2013, trivial, trivial, trivial⟩

theorem a2019 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2019 ⟨trivial, trivial, trivial, trivial⟩

theorem a2020 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2021 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0050.g2021 ⟨a2020, trivial, a2019, trivial⟩

theorem a2022 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2022 ⟨trivial, a2021, trivial⟩

theorem a2023 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2024 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0050.g2024 ⟨a2023, a2022, trivial, trivial, trivial⟩

theorem a2025 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2025 ⟨trivial, a2024, trivial⟩

theorem a2026 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0050.g2026 ⟨trivial, trivial, trivial⟩

theorem a2027 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0050.g2027 ⟨trivial, a2026, trivial, trivial, trivial, trivial⟩

theorem a2028 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0050.g2028 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2029 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2029 ⟨trivial, a2028, trivial⟩

theorem a2030 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0050.g2030 ⟨trivial, a2029, trivial, trivial, trivial, trivial, a2027, trivial⟩

theorem a2031 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0050.g2031 ⟨a2030, a2025, trivial, trivial, a2018, trivial⟩

theorem a2032 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2032 ⟨a2031, a2008, trivial⟩

theorem a2033 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2033 ⟨trivial, trivial, trivial, trivial⟩

theorem a2034 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2034 ⟨trivial, a2033, trivial⟩

theorem a2035 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2035 ⟨trivial, a2034, trivial⟩

theorem a2036 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2036 ⟨a2035, a2032, trivial⟩

theorem a2037 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2037 ⟨trivial, trivial, trivial, trivial⟩

theorem a2038 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2038 ⟨trivial, a2037, trivial⟩

theorem a2039 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2040 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0051.g2040 ⟨a2039, a2038, trivial, trivial⟩

theorem a2041 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0051.g2042 ⟨a2041, a2040, trivial⟩

theorem a2043 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2043 ⟨trivial, a2042, trivial⟩

theorem a2044 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0051.g2044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2045 ⟨trivial, a2044, trivial⟩

theorem a2046 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2046 ⟨trivial, trivial, trivial, trivial⟩

theorem a2047 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2047 ⟨trivial, a2046, trivial⟩

theorem a2048 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0051.g2048 ⟨trivial, a2047, trivial, trivial, trivial, trivial, a2045, trivial⟩

theorem a2049 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0051.g2049 ⟨a2048, a2043, trivial, trivial⟩

theorem a2050 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0051.g2050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2051 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0051.g2051 ⟨a2050, trivial, trivial⟩

theorem a2052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2052 ⟨trivial, a2051, trivial⟩

theorem a2053 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2053 ⟨trivial, a2052, trivial⟩

theorem a2054 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2055 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0051.g2055 ⟨a2054, a2053, trivial, trivial⟩

theorem a2056 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2056 ⟨trivial, a2055, trivial⟩

theorem a2057 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0051.g2057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2058 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0051.g2058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2057, trivial⟩

theorem a2059 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0051.g2059 ⟨a2058, a2056, trivial, a2049, trivial⟩

theorem a2060 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2060 ⟨trivial, trivial, trivial, trivial⟩

theorem a2061 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0051.g2061 ⟨a2060, trivial, trivial⟩

theorem a2062 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2062 ⟨trivial, a2061, trivial⟩

theorem a2063 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0051.g2063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2064 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0051.g2064 ⟨a2063, trivial, trivial, trivial, trivial⟩

theorem a2065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2066 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0051.g2066 ⟨trivial, trivial, trivial, trivial, trivial, a2065, trivial⟩

theorem a2067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0051.g2067 ⟨a2066, a2064, trivial⟩

theorem a2068 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2068 ⟨trivial, a2067, trivial⟩

theorem a2069 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2069 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2070 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2070 ⟨trivial, a2069, trivial⟩

theorem a2071 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2071 ⟨trivial, trivial, trivial, trivial⟩

theorem a2072 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2072 ⟨trivial, a2071, trivial⟩

theorem a2073 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0051.g2073 ⟨trivial, a2072, trivial, trivial, trivial, trivial, a2070, trivial⟩

theorem a2074 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0051.g2074 ⟨a2073, a2068, trivial, trivial, trivial⟩

theorem a2075 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2075 ⟨trivial, trivial, trivial, trivial⟩

theorem a2076 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0051.g2076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0051.g2077 ⟨a2076, a2075, trivial⟩

theorem a2078 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2078 ⟨trivial, a2077, trivial⟩

theorem a2079 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
