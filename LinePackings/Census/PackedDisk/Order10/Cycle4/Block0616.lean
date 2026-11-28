module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0616

private def images : List Nat := [
  0x48828809b8cc201ca64cd048cd0720409b08a331c4009704488c0454271912010538198a43c0434d427410d23011929c61226772a2c1a48048d909b8ea20004349427410d201d3530d048c806455333923230099b9423404853cc0930901014f3208c9448a0464c408ce010d15098e4490a13e50200cd530519208033c062490273151230119a9c6120043494263910121503024c23840434d022a4f008937190a6454c13880920d0530502024833c043464e5090d010d37414243480625d212a2701051629c64480434d8e50910100cd4488e82c024308a3424f008d15110e64c4023e48331511ae0c9b8a83000454d9143ce312244019ed82c02438d0549a59a620230677a804640ce54d2302a6e2311138c1279151434e3045e254927695934808e38d7003a6a230d048d840266e508d08008f928cc48c52518046bd3113660340ab4b8134919158cef72850202483362a13e48200cd12200338ab9b051710065a59204d62339256c04b980ce2a62c34d820113153ccd9004a2be2913660338ab8a6402260e129878a84e20248335c99808c19e2a800899b84a61e2a13080920ce12146011f164c50418046bd5214946011f16240a91848645e59284c20208338ce810025b51212204019ab74d634c26e3b080342440096d43cd3810025b50f34904009af54452810066adc90284c20208339c402670508cd018536120853c50438c09288c341ca1024c22404540c26490f000898384a61c0a13880820cd339820113154804608ce4c66b13906011b05480c988ce4c5659284f820803340671193441630308e30a4a4406b939302b4c0011d23414c48cce608044cd516284e20248341d0330809204a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24640 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 3, 0, 4, 5, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (9, 0xaaea0990bc10efe02adbc0ab6e0791cc1112102adc40692d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24641 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 4, 5, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24642 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 3, 0, 4, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (3, 0x281d50a07802821a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24643 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 3, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24644 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 3, 0, 3, 0, 4, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24645 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 4, 3, 0, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24646 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 3, 0, 4, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24647 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x2ab7d0e1fe0289b40a27240768d01da502ab790e20c0289b00a270043bf538d504d6295662a9028a89662a5598a7d1a0da4078f901e4116423159936406aa0d4a3232702cc27f5028d34c27f4028d3901a80540451404525314f9404df501034111f04e4281358104a7c8529f18028dc52645046825501aa9406ac4bcc642d280caeaaf2873d912aac43881c0a34a028d3c0ab3c4387bc0a34c028d4501a7d406a0501a833f7560fd1513d07600ab623b3dd4e21a9028e24d99ef354174c8ec13240ecc27f6309fe8284fe2f43f8b4eb12bb028a10fe02ad849b30b2488288dccd1e6118844d31e62a8714551bcec46338416296c5473b13033411120111ccc446920f823431749),
      (51, 0x58d8702891901e08307f440a224307f240a22540775901dd9307f200a26f407688c1fca0289b858d20598a8d01e3d5e86180a21f0288800a26b5e56118869c621a798869d6118f1846034d60cd7a0ea5e57957956c40784971e165c785538d964d61f56a5cc02890d2645146835901e0940784d12aae4388240a2210288990e1f102888d01dd740776901ddd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24648 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 3, 0, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24649 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 3, 0, 3, 0, 4, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (64, 0x40786512a940288cded9924077900aae3028a1d01dae0990b00a2837911e010efc598a8501e420447bc0a379406ad4bcc6344aa5912a93028d600ab41028d7101a84406a240ab67028e48d99f42f43f5dabf702ad8dd1c1b647605ca9011e62b912cc27173f81111f0f822cd9a4f0289400a22b0288b80a2786f581d662a74a7c400a352028d540a38a11183101e204077b1b46f06d199d01abd6a5d2cbcdc669ac2599385028e4d91d841e62fc06932)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24650 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 3, 0, 4, 5, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (20, 0x1e613470fce1c6e7512cc0835454798b5814db97a0e95e55ad71e145a97291a0d4598aa1b590650102d29f1c468244633837e2781f0cd0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24651 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24652 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 3, 0, 3, 0, 4, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0xb98fa2a65e2b5b1e24231aa42f6690bd6b98f9e85371b5b1de42323c01e6eb960aac443efc642ae5826b110e9c720271e03aaa92eeab75aaa93ae63eea99748796d6bdc102ba4768e974ab1d0da42f4e90bdaa42f42eab6aa42f5ee63eda14dd28536c9fb43aba4758e975eb1d0cb25556ddb04b76bf2c63a3978e0ed6c71908e0cd505cb25526b11069c720e6dd0b9b7425ca9039b742ac63a8978c687984544b1e2ba4718e978ab1cff16296671a9faaa9428da3ba9975e9ad0e944dd290be3a42f768da3aa14dbe7ed0d944dbe71aa59b74c665a26978c8d12c77944dc64cb07932bd64cb0290ac7e2a3c3896df23acc78c68222a3c4729bbe25b8e729c121ea1d846915ca703),
      (4, 0xc25567095589c78deaaa4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24653 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 5, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24654 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24655 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24656 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 3, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24657 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24658 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 3, 0, 4, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24659 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 3, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24660 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24661 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24662 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 4, 5, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (2, 0xc400d310140)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24663 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24664 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 4, 3, 0, 4, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24665 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24666 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 3, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24667 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 3, 0, 4, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24668 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24669 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 4, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24670 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 4, 3, 0, 4, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24671 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 3, 0, 4, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24672 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24673 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 3, 0, 4, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24674 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 4, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24675 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 4, 3, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24676 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 3, 0, 4, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24677 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 3, 0, 4, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24678 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 4, 3, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24679 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 4, 3, 0, 4, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0616
