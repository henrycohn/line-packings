module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1391

private def images : List Nat := [
  0x1218401a905bad3122ce302925119120271b312233aab202b363922342eb1218401a935bad1122cc202b2819cb012d040aaa619d3012d040a74619cb012757312255a27102f16126833aab88acc3028e41152b02696122612a8f6194400a8e82257702a96126612ad16194400ad09228f91a88102ce61151acc04658d17a84878a9792a2601189a1aca10270711899194400acc72215b9a081024e6115468ad0302a8511d334802451d78a88c55004658519b8c898ace30288511915480465051b38c8a8ace3026851191882b36112233aeba82696122612acf882f4511e61224d55c04650519b8c8482f36122612a8f482756122612acf782f4512223326988269612e612a8f482f16126233aab982f16112233aab002696122612a8f882ef51262332a9782d2512a61220d68a97921e6011519dc04650d17a848102ed81aaa23a69302ad40aee22a510128812a2e65a67882cc30a6a221d5102ef51270332a9582d030aac2224f58ace3029241191982ce30aaa2220d98acc302904114fb0a8c302504114f92a2fbd0e0231237aa71bd0e0231236194400a978224f68ad030274511c96194400a968224f33102012517aa97129c6012d14b29381a48102966114fa8ace3023251189130c023a554de0b00acc22a32451e754c04758556c0c804c047504b6c0c880ace302745118914080339499d99404dc4658c35d608b0a8e3023251189150803310fbc9500444665093b390a15880339498d1925440465053b38c814c0675911a308a04c467588dac10a012b78392253267121c401ab26c2eb1418401ab25bae9129c6012b68b26971acc202904095260ace2026a41a15012d030aac5224f15480339574cd9175004658d192848154c0239135de0d154c0232134ddcb3504022a167c90d55804650519b8c835040231168c94f025d0bd4833cd8a054468588d7c90a00a8e2026a41a0d05446758936c10a14c06859554b88c249568d00f6a04655404758536c0c898ace202aa41a0d03c4aa5cd12b5123414400a976a24f3218400a977aa5150a8c202d0419d320291b2a4e3090d01af4509f0921a512ad030274611c99d4047584b6c0c850ace202b241a0d012ce30ab25220d5098401a6883ad504d84726cb19e348aaf4409e401a4d130c0239155de125440465853ab8c878af442a2023267819020124e62a974b2ce2026a11a15059c46267138d753304022a167d112982cc22a22451e761880122d09514f43612bd4455b8c0809c6012c8532934bacc202903095264c047584bac0c88aacc20268119d574c04658d1a2848128c0232134d5d78b2ca2028e30912]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x1a72484e6e3069c82178c841343705e2b90697bc139c981a72f034e8b04d1e40279000d57d809e3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (45, 0x330a906619e34bdfc1986e80a44801488e029124198c28331b70bcd42319d5c5f34b032a3906630c0cc404198ee0331b906637c02cfb4059f500b3ee0167e002cf9c059f300b3e801677602cee8059dc0a28a301676c02cedc0d6000a28a413624026c4884578480b3fc115e1402cfe838cb100a44a0148961c9bfc3567006ace2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x13288824cf1e4771e87e34b0263db04d1e628a308131ec10e94903585a28a30c7e3668e5c7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 8, 7, 5, 2, 0, 1] 8 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 0, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0xe52849be737348ac0672148c708397d3292dcf6e554a74ab3d994071b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 5, 0, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 8, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 5, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x16875196eda509cea079b695619e8a7c53856c642139d5d41285ab631e55d02ea6cb4941284a7c5604cce6e7f4aacf33de1fd2ba4abede923a8d0a99e1e67e0460974799ecd1438da153294090a47f4a74f33db9d6107)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 5, 0, 8, 7, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0xe5285b268175fc63c5b9f80be99e3132d25ccea0c2cf457f190ae6757)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 8, 7, 5, 2, 0, 1] 6 38 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x1a453867bede554ae8aa9559567bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 8, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (14, 0x1b633f3dc8087863d4db161dd62c2bbe341758b0ce41d05c42d034876e6e8d02db19eda86ca348769)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (16, 0x8a5cfb127e15619e74314748628ea139f7e162c5a9b2d58387eec2d01593374312aa181a1e2ff4cc52476fbe84c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x245285c6a4e0914a06139f823e99e04e7da8fa670139f7a3e997c6a4cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x4a535a92c2125bb704b77ab96ef56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x16eec9a6a3d555a16ea5e0dd35345a4a1934417aa80d394f0ea39d1c79342476684e3cc884f99109d322136644254c88499910973221325c35d4b86b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x34ed5c69daa7cf8a79932f77265ee68bb1ac995ab932b5a0e1fb68bb16cf8ac59b250f2e299e4cbc9c6ccff7f32631662a6189985867a18314dafe7f0dfd06a504a157f26aaf65d6a9b2d1ba2daf745b56e8b6cdcca81b6c9827f4ae52afe6a48ea242a67b69988ecc1df581a72450e35607536c0ea4581d4cb03a9f60752abc373d60c0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (37, 0x326705aad0bac4cb439e61530b399e549b555a17b8e8dc96efae2ddb865bbd7385ae504e7c909cf8fc2d70a2973b449f9258679fbc725378e4d04e7d2d8c7f6a6cb5a0e1fcb0b43064ce60c4aa8f7349b3fd332491dc8fa131db62c436c586da9f2fb18ff35c9036a120c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 0, 8, 7, 5, 2, 0, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (7, 0x155a173b681d16e7c22dce99d59307a4315f4862c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 5, 0, 8, 7, 5, 2, 0, 1] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x7e1eb13944b3f69c90e512bfc4ee0f6bc90b4b393d0f409ca2582825c7e49dc3c4a3d779301)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 8, 7, 5, 2, 0, 1] 10 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 5, 2, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1391
