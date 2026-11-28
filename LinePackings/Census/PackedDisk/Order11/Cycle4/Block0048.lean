module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0048

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 5, 3, 0, 1, 1, 0, 0, 0, 0] 8 255 w = true :=
  ⟨unpackHints 4 16 72 [
      (58, 0x3d5aa8be48100822773bdaa8d648100822753cdaa7d608100821985090c200ceace21a968090a200cc955e0aa184aa40090d3bd530a630053a308a7c532f9c60093818487d562e86028937329138d314fb91a0d508044d5e57a3a4e20231235b8d60b330053a308a7c532f95600937184885562ccba4e20231235b8d60af600937184885562cd271a0a200486d67410a71a0a200486d674bfb028916524f38d30e4350090408ce9d5b3a3830051a308a93d3284260093818487d562e80a4e20231235b8d60a901853a31d0595210a9018519518e59520ac801853a31d059521ad630051a308a93d32843300537308aa4532fab600937184885562cd765660239235c0d781371a0a200486d674bf6600937184885563a3930051a308a93d32846600937184885562cd3a4e20231235b8d60a601853a31d0595210a501853a31d059521ad530051a308a93d328491180b941ccaa4b1b8330051a308a93d3284a30051a308a93d32847600937184885562cd68ce8b1a5c4019a6929300537308aa4532fac600937184885562cd975660241235b4d7a941180b941ccaa4b1de091a0d40804555e53f4600937184885563a3b8008e408cca4d70b108008e408cca4d70b0f8008e408cca4d70b138090a200cc955e0a548090a200cc955e0a5a60093818487d562e87600937184885562cde600937184885563a3c600937184885562cda600937184885562cdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 3, 0, 1, 1, 0, 0, 0, 0] 6 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (6, 0x8d26d3bd44009122bd8d26d3bd44009122bc8d26d3bd44009122bb8d26d3bd44009122ba100d37208a855a0a6a1100f9214ca44e1599)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 3, 0, 1, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 5, 3, 0, 1, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (11, 0x7a46c8d64a200c093a7a46c8d64a200c08f87a46c8d64a200c09135100f84a8c48ce0ce05100f84a8c48ce0cdc5100f84a8c48ce0cb68a46e5ce8c200c19ac7a46c8d64a200c08f60114e408cc8ceb0b990114e408cc8ceb0b4a0114e408cc8ceb0bbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 5, 3, 0, 1, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 3, 0, 1, 1, 0, 0, 0, 0] 7 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (24, 0x7a46c9c68a200c09455100f84a8c48ce0ce51224f610065d6217891224f510066522134f1224f510066522139d0114f92046855b150c0114f92046855b14fb0114f92046855b150d0114f92046855b15b71224f51006652215431224f510066522159b1224f510066522155a0114f92046855b15d21224f510066522150f0114f92046855b16880114f92046855b16600114f92046855b16890114f92046855b16610114f92046855b15d31224f51006656215531224f51006656215c30114f92046855b16770114f92046855b16780114f92046855b1598)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 1, 1, 0, 0, 0, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 1, 0, 0, 0, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x1046549957a630b73010c25391583660b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x599834900910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0048
