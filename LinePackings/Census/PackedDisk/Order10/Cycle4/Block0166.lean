module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0166

private def images : List Nat := [
  0x8081848629f31218401a6b8be4e1a62c011471214401a6c8bc04820469396d011c811a4c8ae2f011931a5661224c201c65c62f011531a5861224a201c6644049bd0261a0b012704098672c027a888849a769a48101c454642610068396999a081018453da29c0c0511c97c40454c6961986510028224f1c5c99b14401a0e1a66c0114714080339699b04a618047a6333304022a2f9204a3008c8a66e801f25118919ccd009527c52434c4022a2f6a26651002821af801337114c38c523008c8a56e69a4a101c44c64f011511a58633040229f2820cc408047aa5012080339738b04e200cc4c64a144803312f928d11008a7c9a833402441f2510cc1008a8c9e89194400a086bc50200ce5cd2c148c0231315ba06928406112f120c0229f28b04a3008c8cd2e81a481018453e6e1a62c011476194400a487c4123090d795700448a93c676a0cd009127c544801b230948796606c0c2521e503c04544696184e200cc4ce2a80a6e30144626628b8c051189048c2441ed2ac0f011911a566121860124a7c44a71804932290126c30a0872e4f011911a5661394401a6c4c4d2200486be2a331020122a7c84a7180493131331020126a8bcd0200486c9ea7c40464c6959991011d31a56650a6c20206724049b8c2821ab14c80339698b151011931a5c678a6c202065a453200cc4c5ea0444664cab72011119d32ada860a6e202065a6428b08071969148c0229f14b0028b08071969]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6640 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6641 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 3, 2, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6642 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0x501290649b44908e0e214c1926e0e2154450ab0e21503023c0b02b424129041fe0107fc041fec19286041fe4107fa0305c003188)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6643 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0x88c01222a88a47fb291ff0a47f8291fe8a47f9194a189817025328c88d311d2a8884e931e328c74d311b21546c8541949b8590ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6644 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 3, 2, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (5, 0xbc23c1949b4b508e2a02b46c853)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6645 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6646 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6647 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 0, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6648 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 3, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (30, 0x3e541045159414fa0f14583c51711142a3c51510817a414de4f14533c5148f95053c515cf145b3c513c4513f11449cef10031c4a8e038d0b02cc24131353878d4e21353880dcf18353868d4e1b321160c7190)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6649 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 3, 0, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x4205e1c8c0f414df11d10d4752d1c4ae925328445d4b11752845d4c117515a98a14731c51d1076fa62da989f474431b5bf96a62791cc73474424889102234b845141114500451431144e4451291144a11cc6d474411a41b26906cc4458211161cbc028491165244586905bda41706905b8ef1033bc408ef10131c4a4c712831c49d9899064269989a0f4732411cc99600865780880c08f4e038e0b02d82c0b50b02d0241300904bc2412e5c26c56d2e4582e6d28d2c4a33e95c9f7222fec74aa3546a3445d215470b845d1c11747d4177847324d28d2a53684d4177947327528d2b4f065c0c1b34d161d1cca14a34b8bc0b6222a6924d4049350524d42473254c718f31c638c718d),
      (36, 0x7a2ee5908941175591cc6f4731d11cc726421bc4514e4731b1a41b4111655f9d617e456dd860b7d17e1d98c91175804907e114569e903e4744151d10a79416dc9094414fadd98cc6a6275d98cb6a6271b50234450f1d583a7560e11d4b24205f10817d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6650 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 3, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6651 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 3, 0, 0, 3, 3, 2, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (65, 0x214a1e85287c8890f1144e214a1c6906c5a41a81116044457e6906704457549112924449491121a416d6905b1a4169290f40a43cf49117a14aa5222fe045d1b852a4614aa0852a8c88a964934d214a97292070a481b49354e255a4114509a41a711161524447373eb524d33853b0e14ec0853b0a14ec1853afcd4e9c353a60d4e99323500444811112104447f1111de08472870ce21c334870cd46c3fa81156878c9711377044dda852a6e08dd21b217204f02)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6652 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 3, 3, 2, 1, 0] 5 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (15, 0xbc0592f082e04558813c0244385910e1a395e74205da395e88c3ad0c71260904b528e8a8a3a00c718c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6653 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6654 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (37, 0x2983b76905c5a4159290f34a43cba5107e880b8292064a4817a113ea7c0799f029e580469600ea6424a990926743f19a0e825804096012e581959a2086683d596055a58186990922542d993072264066950b9a4c1dc96018a58211960152581f2950bfe4c227)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6655 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 3, 2, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6656 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 3, 2, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6657 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6658 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6659 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 3, 2, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6660 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6661 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6662 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6663 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 3, 2, 1, 0] 4 9 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x2a030b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6664 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 2, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6665 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 2, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6666 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 3, 3, 2, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6667 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 2, 0, 3, 3, 2, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6668 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 3, 3, 2, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6669 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6670 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6671 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 0, 3, 3, 2, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6672 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 3, 3, 2, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6673 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 3, 2, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6674 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6675 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6676 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 3, 2, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6677 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6678 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 2, 0, 3, 3, 2, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6679 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 2, 0, 3, 3, 2, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0166
