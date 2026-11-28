module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0048
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0049
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0050
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0051
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0004
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0009
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0010
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0011

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a1920 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0048.g1920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1921 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 3 Block0048.g1921 ⟨a1920, a1919, a1915, a1914, trivial, trivial, trivial⟩

theorem a1922 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1922 ⟨trivial, a1921, trivial⟩

theorem a1923 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0048.g1923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1924 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1924 ⟨a1923, trivial⟩

theorem a1925 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 63 Block0048.g1925 ⟨a1924, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1926 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0048.g1926 ⟨a1925, a1922, a1913, a1911, trivial, trivial, trivial, a1910, trivial⟩

theorem a1927 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 2 Block0048.g1927 ⟨a1926, a1904, a1858, a1851, trivial, a1846, trivial⟩

theorem a1928 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0048.g1928 ⟨a1927, a1817, a1650, a1632, trivial⟩

theorem a1929 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1929 ⟨a1928, trivial⟩

theorem a1930 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1930 ⟨a1929, a1540, trivial⟩

theorem a1931 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1931 ⟨a1930, a786, trivial⟩

theorem a1932 : GoodAt (mkPar 11 4) tab11 [0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1932 ⟨a1931, trivial⟩

theorem a1933 : GoodAt (mkPar 11 4) tab11 [0, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1933 ⟨a1932, trivial⟩

theorem a1934 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1934 ⟨trivial, trivial, trivial⟩

theorem a1935 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1935 ⟨trivial, a1934, trivial⟩

theorem a1936 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1936 ⟨a1935, trivial⟩

theorem a1937 : GoodAt (mkPar 11 4) tab11 [0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1937 ⟨a1936, trivial⟩

theorem a1938 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1938 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1939 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0048.g1939 ⟨a1938, trivial, trivial, trivial⟩

theorem a1940 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1940 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1941 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0048.g1941 ⟨a1940, trivial, a1939, trivial⟩

theorem a1942 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1942 ⟨a1941, trivial⟩

theorem a1943 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1943 ⟨a1942, trivial⟩

theorem a1944 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0048.g1944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1945 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0048.g1945 ⟨a1944, trivial, trivial⟩

theorem a1946 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0048.g1946 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1947 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0048.g1947 ⟨a1946, trivial, trivial⟩

theorem a1948 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1948 ⟨trivial, a1947, trivial⟩

theorem a1949 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0048.g1949 ⟨trivial, trivial, trivial, trivial⟩

theorem a1950 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1950 ⟨trivial, trivial, trivial⟩

theorem a1951 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0048.g1951 ⟨trivial, a1950, trivial, trivial, a1949, trivial⟩

theorem a1952 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0048.g1952 ⟨a1951, a1948, trivial, trivial⟩

theorem a1953 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0048.g1953 ⟨a1952, trivial⟩

theorem a1954 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0048.g1954 ⟨trivial, a1953, a1945, trivial⟩

theorem a1955 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0048.g1955 ⟨a1954, a1943, trivial⟩

theorem a1956 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1956 ⟨trivial, trivial, trivial⟩

theorem a1957 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0048.g1957 ⟨a1956, trivial, trivial⟩

theorem a1958 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0048.g1958 ⟨trivial, trivial, trivial⟩

theorem a1959 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0048.g1959 ⟨trivial, a1958, trivial⟩

theorem a1960 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1961 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0049.g1961 ⟨a1960, trivial, trivial⟩

theorem a1962 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1962 ⟨trivial, a1961, trivial⟩

theorem a1963 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1963 ⟨trivial, a1962, trivial⟩

theorem a1964 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1964 ⟨trivial, trivial, trivial, trivial⟩

theorem a1965 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1965 ⟨trivial, a1964, trivial⟩

theorem a1966 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1966 ⟨trivial, a1965, trivial⟩

theorem a1967 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1967 ⟨trivial, a1966, trivial⟩

theorem a1968 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1968 ⟨trivial, trivial, trivial, trivial⟩

theorem a1969 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1969 ⟨trivial, a1968, trivial⟩

theorem a1970 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1970 ⟨trivial, a1969, trivial⟩

theorem a1971 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0049.g1971 ⟨trivial, trivial, trivial, a1970, trivial⟩

theorem a1972 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0049.g1972 ⟨a1971, a1967, trivial, a1963, trivial⟩

theorem a1973 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0049.g1973 ⟨a1972, a1959, a1957, trivial⟩

theorem a1974 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1974 ⟨trivial, trivial, trivial, trivial⟩

theorem a1975 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1975 ⟨trivial, a1974, trivial⟩

theorem a1976 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0049.g1976 ⟨trivial, a1975, trivial, trivial⟩

theorem a1977 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1977 ⟨trivial, trivial, trivial⟩

theorem a1978 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0049.g1978 ⟨trivial, trivial, trivial, trivial⟩

theorem a1979 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1980 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1980 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1981 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0049.g1981 ⟨a1980, trivial, trivial, a1979, trivial⟩

theorem a1982 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0049.g1982 ⟨a1981, a1978, trivial⟩

theorem a1983 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1984 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0049.g1984 ⟨a1983, trivial, trivial, trivial⟩

theorem a1985 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1985 ⟨trivial, a1984, trivial⟩

theorem a1986 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0049.g1986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1987 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0049.g1987 ⟨a1986, trivial, trivial, trivial, trivial⟩

theorem a1988 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0049.g1988 ⟨trivial, trivial, trivial⟩

theorem a1989 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1989 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1990 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0049.g1990 ⟨a1989, a1988, trivial, trivial, a1987, trivial⟩

theorem a1991 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0049.g1991 ⟨a1990, a1985, trivial, trivial, a1982, trivial⟩

theorem a1992 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1993 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0049.g1993 ⟨a1992, trivial, trivial, trivial, trivial, trivial⟩

theorem a1994 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0049.g1994 ⟨a1993, trivial, trivial, trivial⟩

theorem a1995 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1995 ⟨trivial, a1994, trivial⟩

theorem a1996 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0049.g1996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1997 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0049.g1997 ⟨trivial, a1996, trivial⟩

theorem a1998 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0049.g1998 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1999 : GoodAt (mkPar 11 4) tab11 [5, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0049.g1999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1998, trivial⟩

theorem a2000 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0050.g2000 ⟨a1999, a1997, trivial, trivial, trivial, trivial, trivial⟩

theorem a2001 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2002 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0050.g2002 ⟨a2001, trivial, trivial, trivial, trivial, trivial⟩

theorem a2003 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2003 ⟨trivial, a2002, trivial⟩

theorem a2004 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2005 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0050.g2005 ⟨trivial, trivial, trivial⟩

theorem a2006 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0050.g2006 ⟨trivial, a2005, trivial, trivial, trivial, a2004, trivial⟩

theorem a2007 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0050.g2007 ⟨a2006, a2003, trivial, trivial, trivial, a2000, trivial⟩

theorem a2008 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0050.g2008 ⟨a2007, a1995, a1991, trivial⟩

theorem a2009 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2009 ⟨trivial, trivial, trivial, trivial⟩

theorem a2010 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2010 ⟨trivial, a2009, trivial⟩

theorem a2011 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2011 ⟨a2010, a2008, trivial⟩

theorem a2012 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0050.g2012 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2013 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0050.g2013 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2014 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0050.g2014 ⟨a2013, a2012, trivial⟩

theorem a2015 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2015 ⟨trivial, trivial, trivial, trivial⟩

theorem a2016 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2016 ⟨trivial, a2015, trivial⟩

theorem a2017 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0050.g2017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2018 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0050.g2018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2017, trivial⟩

theorem a2019 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0050.g2019 ⟨a2018, a2016, trivial, trivial, trivial, a2014, trivial⟩

theorem a2020 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2020 ⟨trivial, trivial, trivial, trivial⟩

theorem a2021 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2021 ⟨trivial, a2020, trivial⟩

theorem a2022 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2023 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0050.g2023 ⟨a2022, a2021, trivial, trivial, trivial⟩

theorem a2024 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2024 ⟨trivial, a2023, trivial⟩

theorem a2025 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2026 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2027 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2027 ⟨trivial, a2026, trivial⟩

theorem a2028 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0050.g2028 ⟨trivial, a2027, trivial, trivial, trivial, trivial, a2025, trivial⟩

theorem a2029 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0050.g2029 ⟨a2028, a2024, a2019, trivial⟩

theorem a2030 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0050.g2030 ⟨trivial, trivial, trivial, trivial⟩

theorem a2031 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2032 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0050.g2032 ⟨a2031, trivial, trivial, trivial, trivial, a2030, trivial⟩

theorem a2033 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0050.g2033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2034 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0050.g2034 ⟨a2033, trivial, trivial, trivial, trivial, trivial⟩

theorem a2035 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2035 ⟨trivial, a2034, trivial⟩

theorem a2036 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0050.g2036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2037 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0050.g2037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2036, trivial⟩

theorem a2038 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0050.g2038 ⟨a2037, a2035, trivial, a2032, trivial⟩

theorem a2039 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0050.g2039 ⟨trivial, a2038, trivial⟩

theorem a2040 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2041 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0051.g2041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2042 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2042 ⟨trivial, a2041, trivial⟩

theorem a2043 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0051.g2043 ⟨trivial, a2042, trivial, a2040, trivial⟩

theorem a2044 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2045 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0051.g2045 ⟨trivial, trivial, trivial, trivial, a2044, trivial⟩

theorem a2046 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2046 ⟨trivial, a2045, trivial⟩

theorem a2047 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0051.g2047 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2048 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0051.g2048 ⟨a2047, a2046, trivial, trivial, trivial, a2043, trivial⟩

theorem a2049 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0051.g2049 ⟨a2048, a2039, trivial, trivial, trivial, a2029, trivial⟩

theorem a2050 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0051.g2050 ⟨a2049, a2011, a1977, a1976, trivial, trivial⟩

theorem a2051 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0051.g2051 ⟨a2050, a1973, trivial, trivial⟩

theorem a2052 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2052 ⟨trivial, trivial, trivial, trivial⟩

theorem a2053 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2053 ⟨trivial, a2052, trivial⟩

theorem a2054 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2054 ⟨trivial, a2053, trivial⟩

theorem a2055 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2055 ⟨trivial, a2054, trivial⟩

theorem a2056 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0051.g2056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2057 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0051.g2057 ⟨a2056, a2055, trivial, trivial, trivial, trivial⟩

theorem a2058 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0051.g2058 ⟨a2057, trivial, trivial, trivial⟩

theorem a2059 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0051.g2059 ⟨trivial, trivial, trivial, trivial⟩

theorem a2060 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2060 ⟨trivial, a2059, trivial⟩

theorem a2061 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0051.g2061 ⟨trivial, trivial, trivial⟩

theorem a2062 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2062 ⟨trivial, a2061, trivial⟩

theorem a2063 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2064 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0051.g2064 ⟨a2063, a2062, trivial, trivial, trivial, a2060, trivial⟩

theorem a2065 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2066 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0051.g2066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2065, trivial⟩

theorem a2067 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0051.g2067 ⟨a2066, a2064, trivial⟩

theorem a2068 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0051.g2068 ⟨trivial, trivial, trivial⟩

theorem a2069 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0051.g2069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a2070 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2070 ⟨trivial, a2069, trivial⟩

theorem a2071 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0051.g2071 ⟨trivial, trivial, trivial⟩

theorem a2072 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2072 ⟨trivial, a2071, trivial⟩

theorem a2073 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2074 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0051.g2074 ⟨a2073, a2072, trivial, trivial, trivial, a2070, trivial⟩

theorem a2075 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2076 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0051.g2076 ⟨a2075, trivial, trivial, trivial, trivial⟩

theorem a2077 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0051.g2077 ⟨trivial, a2076, trivial⟩

theorem a2078 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0051.g2078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a2079 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0051.g2079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a2078, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
