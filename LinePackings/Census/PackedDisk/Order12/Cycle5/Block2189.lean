module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2189

private def images : List Nat := [
  0x13aa8300978494c142ea300924518e05a24618545490e05a626114e34114b48d05b6a02392375ab3100893c58a65ab1100933bd4801a02ab09243d5658db2ba6143008e34ae82004f8d14cb40ce5d66023123b3934011878c94274136011879d142510149b2c243e27b4533011835d5c6510148cec2435e7610144bac254667a204a7cae023227a204a7cac023227342ee408159b08a710174cea683563b3133011c35d6061224a81817a308e73135012035de46532c271014448d012a88200cd95e0eb22910094f3cd84a5df2011476c10295aaf0090d3c54471a15100974cd8a012066285693d1412a48200d76d60e01a044095574d96011c6a285683512920506d2e033965342f22004d7d10ab556e34a034b08033ab0200576c90a342a8200577c94c1228a30091b4d8eb3234011477c90263a76011478d10233ab02004dbc90a619d410093bc54891a140090dbbd44121ea91817a309041a540094fbc58401a044095674d943326e20055b410a12a48200d7855cc1224a30097a458e33a6c10091b5148510128da82435e70118e408d5bae120118e408d6aae121220e200d5b4d8a33aac100938d948009166115479e33546e261014448cea3ec09204a230d0510127d2e2441a7510128d2e2435e7552e261012440ce95e808204a230ce342f20090d7d14465a34011477c9021228a300978cd8e55a2261014448ce100978224a79db5a5de09204a230d07890a91814b3090b9a122004d7d10a1d5706de4e200c81d56e95a0c200c88aac261014448cea0900bb64a238d060082bd5ca448d0bba15100893cd8aad991100933bd486da910090f3cd44118106de44726ab8cd35011835ddc6b0948710146c8d0bbab3100893c58aab2d1100933bd48748d4200506d90a820d4200527d94c800c49204e65954b094861014940cea114c408169b8d060086b284e849149090a81814b308e040d56caee48d65900c4409507599491a0e40817ab08a71a12200576d10a1180ebca04626ab1180eac2c46266bb9a0e408159b08ab9a482004f8d14ca99d0200576c90aa9a08200577c94c71a122004dbd10a118106d244726ebb2a8261012440cea99d02004dbc90aa0948200cd95a0ebaa8261012440ce999cc10091b5148]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87560 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 1, 0, 3, 0, 0, 6, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (64, 0x37946e65bfacc1b9f24706f25a8da9b83a9238380f56284b87b691c1b91288688aa820fceb88944501d53723647544a2bc005b290e00e9bc9062a8fee81024cfba4f9547f03c6da27705bcee0969bca3639ad4a60db14de5141bca3434daae65bf5cc1b669836c22f71565bbeecaa84f14509127ebd64b54288ea8b10f6f91eac583905d82f0018449081b6dcc3342fc5e3b38a3dc413e6ea052368453fd87e74d0291c61adb642f000844a2a074fd209a1480a4d300170d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87561 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 1, 0, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87562 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 6, 1, 0, 3, 0, 0, 6, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x6d5e5eaca9c5a84cca93532526a5ea4d46949a9034324b526a3aa4d48d49a9ba93534526a4aa4d4a949a9d293528526a5aa4d8c155734a93624526c54cea6bd9d4dc279b554f369e9e6d393cda4279b41646ac8aaacb191aad32355d646a96c8d5458ce7c319cf06339dec673658ce6ab23559612508c8d52984947319ceb6339d4c253ad7124a2e24835c48d8b891d17d0a82e246f5c48ecb892b17124cae24785c4900be85657d23b2e24825c4b48be95ed712c9ae25955c4adab895ed6ca802d94f65b29eab653a56ca70a935315654aca4d46549a8facad73526a38a4d48949a9b2b2a53526a48a4d4a549a9ca93527526a58a4d8bd55735293623526c4ea04e19409d2279b544f369aa04e0d3cda3a79b40),
      (96, 0x7fc16181cde262e7fc2aa70a6d1d6a54575c8b65d7d1f6b9e65f7f0d4af6323d868fabb4d3b73ccd25e933d6d26db9e66b315da6d9d8dda3b7eb6763968ee02d1dbfd93dbfb0d1f2b92365c528a38a5155f499ab927f2bf34dcbd265ada4d957cb5ea2cdac2a7f0a6d1d8b92695c8b87443c1d90c2114b997688957c86109a135653d9976770653fe10895ec68f57a223de0ecd535052a23d2182ba5e90ac860af90c163315d8e57b1b4bd2147fc15d2bd8d5eab1049c3a790c160a5442a3d54b46e75d52a2231738762154b442a8186874f0d0faa1a1e6c2aa2a5654e0aca90e08d5940b7407fc212fbbeb9eafcbbc92af768bbaa545b5d63753913606f674edabc9dbd7eeb7b3b3714b7edebf99b4811b7b3aa),
      (25, 0x57d350cbec69a3832af62eee76faecc6e8197d8d65e9093fe0b1c9f0df315d971690a62d211c5a42b8b484b16909c9c3eac7e6f0a544323d540e2d21052a22717386b0b3aecbd210)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87563 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 3, 0, 0, 6, 4, 1] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x3643cb6bce4cd761cba8190350326e9cbcc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87564 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87565 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87566 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87567 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87568 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87569 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 3, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87570 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87571 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 0, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87572 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 3, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87573 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 3, 3, 0, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87574 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 3, 0, 0, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87575 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87576 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87577 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 0, 6, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87578 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87579 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87580 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87581 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87582 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87583 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87584 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87585 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87586 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87587 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87588 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87589 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87590 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87591 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87592 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87593 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87594 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87595 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87596 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87597 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87598 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87599 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2189
