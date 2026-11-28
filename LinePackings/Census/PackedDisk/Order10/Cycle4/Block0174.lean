module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0174

private def images : List Nat := [
  0x526100672d3114944019cc4c4ca20048835f204dc61220d2ac4c200ce9ad3112880332514be601220f69d448004893da7511a24426f3a8808004a93da7491881008a9c4ef7894d9c4e9201c4009109b4ea14dc60114c4c4d040804629f38808a93ced40a02449af3a88011006646697aa1240804628ef6008a9c4ef4098a2004893cf17c64c200465a4081008a79db011804545e99b0c0122136bd441180464e295b80022a2f3b502028801220d3bc117b08011969100cc9c52f511f3828803090d8be4a200c24344c3008a93d31118045426f4b05361804429f1145860110a93de022a511a58614d8401a0e5a4515100673269145860124a7a44a200cc9c52f7808c94469599b1928407112730804545f36a20f9284061127138c0232514acc4009126be2a138c0232295cdd3618048a46b3204022a2f6c940232511a5c6110066452f92802332512adc831002441b37a844019d35c52c741020124a3b44c3008a9bd311100674d698b1b192040711475008c8cc6971a6f51002821a71100664d317a802332332adc8008ce8ccab6a20f92040611479be081018451c46011527c52c0008c7c46959a6022a0f1a5861414401a4c4bc807c24a3312320232530ce48c049c0c2521ed1218401a0e5cd2372e713b0803394400a086ccce820406115233a4810184544048204663a6b12144019cc9c4ce510028224d0126e30948834489b8c0511911218401a0e9ac047204653233011c81194c944487b08081973944402292f3b4049c102619cb011f24098682e0e200485c9a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 2, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x821480ccc30333440ccd20626b40ccd403335814a76033354048c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 3, 0, 2, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (38, 0x2804f0985682013709856726159898fd2242db48852e2214fc885402039047cea41c3a1048b00122c0448a87122c0c48ecf19155048b04123b4064555122a2468ead191558580b11602f048b05153ab43850d122a2844ecd0e143c340e70d03a0340e90b02902c0a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 2, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 2, 3, 3, 2, 1, 0] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 3, 3, 2, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 3, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 3, 3, 2, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0xb40732d01c4a806b2a01c4a8073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0x101377424310f4c09404de0f4c0d3f480cf4c0c39039ce823a390384dc13c32234cc88d2322344d08e1322350c88d5310550bf192)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 3, 0, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x164aab573aed558df5141f11886152300d45c494621fd48aa45141d5188804d0295340a44e0224e823e4d0285188844b266921a0946220d1888531064d140a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 3, 0, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 3, 3, 3, 2, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x1649f2593abd8186142431581862592e358185b60617564ff03f4810fd1f73903a4e40e84e021ce823b390389789aa4b25cd7173a5c5cf17173b3106116c504)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 3, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0x6402ed64b14593cfcd090634241d8c846)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 3, 3, 2, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x19c0e5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 3, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0x1b41946d064db41926d0611b41836d0615b41546d054db4155630f318c8186d0645b41826d0549b41816d05458c3ce632069b403f630e7da8548680381a00ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 3, 3, 2, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 3, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 3, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 3, 3, 2, 1, 0] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 3, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 3, 3, 2, 1, 0] 4 12 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0x6f0321bc0ca6f021dbc0cc6f0225bc0d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x7101a9c42a6710ac1c423a710a9dc42b17108edc42b57108f9c42a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (47, 0x164aad9534b50855392039638c4a42439e1492b8e312640d2690349e2881a85236548bfa8e312238c478d327a34ca2522a66390ee8d3259489d48a2062288467a02f21499888c66e1c0ea7a02c61497180c7160c54880c711ff1c77cc649d40ba7502ed380d13a0aa5e80b07918d5dc66b7719eddc6797719e8c41947502ddcc073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (64, 0xb42062d03ccb20556c8153b20552c8185b2060ec8184b2064ac8193b20652c4a00ae254a589fe9839fe9c907ac13fab0505ac1411900afaa0289900b7a5235e948d9a5236258b74962dce58b76a5235a6092ca7241a58b72962dc658b759f620e7d8829f6212a48d5a923529c8e1961c425870f961c469468b9f5b7e7d6de9f5b8260972a35cee8d73ca35cea60973a030c680c299f5b72609999d2216748839b68266099a9619ea586799619ee5866b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 3, 3, 3, 2, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 3, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 4, 0, 3, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0174
