module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0048
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0049
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0050
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0051
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0011

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a1920 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1920 ⟨trivial, trivial, trivial⟩

theorem a1921 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1921 ⟨trivial, trivial, trivial, trivial⟩

theorem a1922 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1922 ⟨trivial, a1921, trivial⟩

theorem a1923 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0048.g1923 ⟨trivial, a1922, trivial, trivial, a1920, trivial⟩

theorem a1924 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1924 ⟨a1923, a1919, trivial⟩

theorem a1925 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1925 ⟨trivial, trivial, trivial⟩

theorem a1926 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1926 ⟨trivial, a1925, trivial⟩

theorem a1927 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1927 ⟨trivial, a1926, trivial⟩

theorem a1928 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1928 ⟨trivial, trivial, trivial, trivial⟩

theorem a1929 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1929 ⟨trivial, trivial, trivial, trivial⟩

theorem a1930 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1930 ⟨trivial, a1929, trivial⟩

theorem a1931 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0048.g1931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1932 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0048.g1932 ⟨a1931, a1930, trivial, trivial, trivial, a1928, trivial⟩

theorem a1933 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0048.g1933 ⟨a1932, a1927, a1924, trivial⟩

theorem a1934 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1935 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1935 ⟨trivial, trivial, trivial⟩

theorem a1936 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1937 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0048.g1937 ⟨a1936, a1935, a1934, trivial⟩

theorem a1938 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1938 ⟨trivial, a1937, trivial⟩

theorem a1939 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0048.g1939 ⟨trivial, a1938, trivial, trivial⟩

theorem a1940 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1941 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1941 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1942 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0048.g1942 ⟨a1941, trivial, a1940, trivial⟩

theorem a1943 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1943 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1944 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0048.g1944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1945 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0048.g1945 ⟨a1944, trivial, a1943, trivial⟩

theorem a1946 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1946 ⟨trivial, a1945, trivial⟩

theorem a1947 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1948 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0048.g1948 ⟨trivial, trivial, a1947, trivial⟩

theorem a1949 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1950 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1950 ⟨trivial, a1949, trivial⟩

theorem a1951 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0048.g1951 ⟨trivial, a1950, trivial, trivial, trivial, a1948, trivial⟩

theorem a1952 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0048.g1952 ⟨a1951, a1946, a1942, trivial⟩

theorem a1953 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1953 ⟨trivial, trivial, trivial, trivial⟩

theorem a1954 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1955 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0048.g1955 ⟨a1954, trivial, trivial, trivial⟩

theorem a1956 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1956 ⟨trivial, a1955, trivial⟩

theorem a1957 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1958 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0048.g1958 ⟨a1957, a1956, a1953, trivial⟩

theorem a1959 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1959 ⟨trivial, a1958, trivial⟩

theorem a1960 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1960 ⟨trivial, trivial, trivial, trivial⟩

theorem a1961 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1961 ⟨trivial, a1960, trivial⟩

theorem a1962 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0049.g1962 ⟨trivial, a1961, trivial, trivial, trivial⟩

theorem a1963 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1964 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1964 ⟨trivial, a1963, trivial⟩

theorem a1965 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0049.g1965 ⟨trivial, a1964, trivial, trivial, trivial⟩

theorem a1966 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1966 ⟨trivial, a1965, trivial⟩

theorem a1967 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0049.g1967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1968 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0049.g1968 ⟨a1967, a1966, trivial, trivial, trivial, a1962, trivial⟩

theorem a1969 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0049.g1969 ⟨a1968, a1959, a1952, trivial⟩

theorem a1970 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1970 ⟨trivial, trivial, trivial, trivial⟩

theorem a1971 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1971 ⟨trivial, a1970, trivial⟩

theorem a1972 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0049.g1972 ⟨a1971, a1969, trivial⟩

theorem a1973 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1974 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0049.g1974 ⟨trivial, trivial, a1973, trivial⟩

theorem a1975 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1975 ⟨trivial, trivial, trivial⟩

theorem a1976 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0049.g1976 ⟨trivial, a1975, a1974, trivial⟩

theorem a1977 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1977 ⟨trivial, trivial, trivial, trivial⟩

theorem a1978 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1978 ⟨trivial, a1977, trivial⟩

theorem a1979 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0049.g1979 ⟨trivial, a1978, trivial, a1976, trivial⟩

theorem a1980 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1980 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1981 : GoodAt (mkPar 10 4) tab10 [1, 2, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0049.g1981 ⟨a1980, trivial⟩

theorem a1982 : GoodAt (mkPar 10 4) tab10 [2, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0049.g1982 ⟨trivial, a1981, trivial, trivial⟩

theorem a1983 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1984 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1984 ⟨trivial, a1983, trivial⟩

theorem a1985 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0049.g1985 ⟨trivial, a1984, trivial, trivial, trivial⟩

theorem a1986 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1987 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1987 ⟨trivial, a1986, trivial⟩

theorem a1988 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0049.g1988 ⟨trivial, a1987, trivial, a1985, trivial⟩

theorem a1989 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1989 ⟨trivial, a1988, trivial⟩

theorem a1990 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1990 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1991 : GoodAt (mkPar 10 4) tab10 [4, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0049.g1991 ⟨a1990, trivial⟩

theorem a1992 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0049.g1992 ⟨a1991, trivial, trivial, trivial, trivial, trivial⟩

theorem a1993 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 10 Block0049.g1993 ⟨a1992, a1989, trivial, a1982, trivial, a1979, trivial⟩

theorem a1994 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 10 Block0049.g1994 ⟨a1993, a1972, trivial, a1939, trivial, a1933, trivial⟩

theorem a1995 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0049.g1995 ⟨a1994, a1913, a1844, trivial, a1834, trivial⟩

theorem a1996 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0049.g1996 ⟨a1995, trivial, trivial⟩

theorem a1997 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1997 ⟨trivial, trivial, trivial⟩

theorem a1998 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1998 ⟨trivial, a1997, trivial⟩

theorem a1999 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0049.g1999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2000 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0050.g2000 ⟨a1999, a1998, trivial, trivial⟩

theorem a2001 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0050.g2001 ⟨a2000, trivial⟩

theorem a2002 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2002 ⟨trivial, trivial, trivial, trivial⟩

theorem a2003 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0050.g2003 ⟨a2002, trivial⟩

theorem a2004 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2004 ⟨trivial, a2003, trivial⟩

theorem a2005 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0050.g2005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2006 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0050.g2006 ⟨a2005, a2004, trivial, a2001, trivial⟩

theorem a2007 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0050.g2007 ⟨a2006, trivial, trivial⟩

theorem a2008 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2008 ⟨trivial, trivial, trivial, trivial⟩

theorem a2009 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0050.g2009 ⟨trivial, trivial, trivial, a2008, trivial⟩

theorem a2010 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0050.g2010 ⟨a2009, trivial, a2007, trivial⟩

theorem a2011 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0050.g2011 ⟨trivial, trivial, trivial⟩

theorem a2012 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2013 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0050.g2013 ⟨a2012, trivial, trivial, trivial, trivial⟩

theorem a2014 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2015 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2015 ⟨a2014, a2013, trivial⟩

theorem a2016 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2016 ⟨trivial, trivial, trivial, trivial⟩

theorem a2017 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2017 ⟨trivial, a2016, trivial⟩

theorem a2018 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2018 ⟨trivial, trivial, trivial, trivial⟩

theorem a2019 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0050.g2019 ⟨trivial, trivial, trivial⟩

theorem a2020 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0050.g2020 ⟨trivial, a2019, trivial, trivial, trivial, a2018, trivial⟩

theorem a2021 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0050.g2021 ⟨a2020, a2017, trivial, trivial, a2015, trivial⟩

theorem a2022 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0050.g2022 ⟨a2021, trivial, trivial⟩

theorem a2023 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0050.g2023 ⟨trivial, trivial, trivial⟩

theorem a2024 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2024 ⟨trivial, a2023, trivial⟩

theorem a2025 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2026 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0050.g2026 ⟨a2025, a2024, trivial, trivial⟩

theorem a2027 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2027 ⟨trivial, trivial, trivial, trivial⟩

theorem a2028 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2028 ⟨trivial, a2027, trivial⟩

theorem a2029 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2030 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0050.g2030 ⟨a2029, a2028, trivial, trivial, a2026, trivial⟩

theorem a2031 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2031 ⟨a2030, a2022, trivial⟩

theorem a2032 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2032 ⟨trivial, a2031, trivial⟩

theorem a2033 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2033 ⟨trivial, trivial, trivial, trivial⟩

theorem a2034 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0050.g2034 ⟨a2033, trivial⟩

theorem a2035 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2035 ⟨trivial, a2034, trivial⟩

theorem a2036 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0050.g2036 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2037 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0050.g2037 ⟨a2036, a2035, trivial, trivial⟩

theorem a2038 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0050.g2038 ⟨trivial, trivial, trivial, a2037, trivial⟩

theorem a2039 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0050.g2039 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2040 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2040 ⟨trivial, a2039, trivial⟩

theorem a2041 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2041 ⟨trivial, a2040, trivial⟩

theorem a2042 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2042 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2043 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2043 ⟨trivial, a2042, trivial⟩

theorem a2044 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2044 ⟨trivial, trivial, trivial, trivial⟩

theorem a2045 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2045 ⟨trivial, a2044, trivial⟩

theorem a2046 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0051.g2046 ⟨trivial, a2045, trivial, trivial, trivial, a2043, trivial⟩

theorem a2047 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0051.g2047 ⟨a2046, a2041, trivial, trivial⟩

theorem a2048 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2048 ⟨trivial, trivial, trivial, trivial⟩

theorem a2049 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2049 ⟨trivial, a2048, trivial⟩

theorem a2050 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0051.g2050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2051 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0051.g2051 ⟨a2050, a2049, a2047, trivial⟩

theorem a2052 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2052 ⟨trivial, a2051, trivial⟩

theorem a2053 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0051.g2053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2054 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0051.g2054 ⟨trivial, trivial, trivial, trivial, a2053, trivial⟩

theorem a2055 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0051.g2055 ⟨trivial, trivial, trivial⟩

theorem a2056 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0051.g2056 ⟨trivial, a2055, trivial, trivial, trivial⟩

theorem a2057 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0051.g2057 ⟨trivial, trivial, trivial, a2056, trivial⟩

theorem a2058 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2058 ⟨trivial, a2057, trivial⟩

theorem a2059 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0051.g2059 ⟨trivial, a2058, trivial, trivial, trivial, trivial, a2054, trivial⟩

theorem a2060 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0051.g2060 ⟨a2059, a2052, trivial, trivial, trivial, trivial, a2038, trivial⟩

theorem a2061 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0051.g2061 ⟨a2060, a2032, a2011, trivial, trivial, a2010, trivial⟩

theorem a2062 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0051.g2062 ⟨a2061, trivial, trivial⟩

theorem a2063 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2064 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0051.g2064 ⟨a2063, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2065 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0051.g2065 ⟨a2064, trivial, trivial⟩

theorem a2066 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2066 ⟨trivial, a2065, trivial⟩

theorem a2067 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0051.g2067 ⟨a2066, a2062, trivial⟩

theorem a2068 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2069 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2069 ⟨trivial, a2068, trivial⟩

theorem a2070 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2070 ⟨trivial, trivial, trivial, trivial⟩

theorem a2071 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2071 ⟨trivial, a2070, trivial⟩

theorem a2072 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0051.g2072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2073 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0051.g2073 ⟨a2072, a2071, trivial, a2069, trivial⟩

theorem a2074 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0051.g2074 ⟨a2073, trivial, trivial⟩

theorem a2075 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2075 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2076 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0051.g2076 ⟨a2075, trivial, trivial, trivial⟩

theorem a2077 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0051.g2077 ⟨a2076, a2074, trivial⟩

theorem a2078 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0051.g2078 ⟨trivial, trivial, trivial⟩

theorem a2079 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2079 ⟨trivial, a2078, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
