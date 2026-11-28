module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0644

private def images : List Nat := [
  0xacdc26181041156b4dc261810411549d5c2618104115675602618124115604dc26181041154a5dc26181041152b51c261810411529d9c2618104115401050a224bbb4efb39808184a2225575a026181241154a59c26181041152039808184a22255051c261810411520105052255bb4ef82dc09184c2229702dc08184c2225514a0e01989ad94404d807184a222155d5c08184c22257b2e0271812411940598e11a055d6481c68c4cec033965aadc08184c22257aae02718124119682e42718144119602e027181241194755808184a22257b4d807184a22215acd807184a2221701050619d7aad33]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 4, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 3, 0, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 4, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 3, 0, 4, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 3, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 3, 0, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 4, 3, 0, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 3, 0, 4, 3, 1, 0] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 3, 0, 4, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 4, 3, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 4, 3, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (96, 0x84b8842df0216f210b7a085bd842d5c216b2208bd084980c33c0619de208c0186678c33386199ad0cc0084990424c42125ec00796003a3001d46194630ca1103e1042ced800cc690353481a2c40c962042b10b858864ac42c16214c591292c88b164454e1e7e70f0c38785964490b22205910f2c893164450b222670f3a387811c3cece1e0670f012c899aa3a30b22625913254745a62ff0d216880bd434859964494b222459111387941c3becd216459123240528c32346191830c8a084fc0427cc213e230c781863a8c31c4618f230c77186398425dc212e810978084bb0425c8216fa10b58085ad0c32986194830ca2103e2881f0c2167800c30),
      (96, 0x18679882314619a010937186658c334c619a830cd61866a8c3330212002087c1043d8424046194a30ca7103e31a3c10d1e7868f053473d9c3dac41186208791043d081f10d204c6900c348051a4090d204ab1020403e92c42dd620d8b10b958866ac43216215eb10a53873ebc43dde21ec70e7e3873e3c43c9e21e0f10f3788789c39e0e1cf270e77788771c3909e21d8f10ed38720a62fe8d215480bec348549c3a18e1d06f1102788809c3a1de2200f11037887fb43308e1d0870e723874138028dc0148e00a27887d3c43e4e1ce8690a870050b8027c213e0109ed084f70c322c61912109f2084f78427b0618e830c701863b0c31c8212e610975),
      (32, 0x7888bbc4460d1df8f112a3479abc4480d1e6cf111e78890bc4435e221cf11227888f9a3cb4d1dfa68f2e34797bc4418d1eecf1104788829a3dc0d1ee2590fd2c87f1a39d9e221070f6c788838c33c4619e4208c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 5, 3, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 21 [
      (96, 0xf44c2f61fcb7197bb8cbbec3fcf61fc771953b8ca8dc6586e32bfb0fa7d87dbec3ec722d2f91695d87f5ec3fa6e331b71987d87fcdc65f6e32ff71979b8cbaec3fdf61febb0fe7a8070d4034ea01af71967b8cb1ec3ed722d27500d5b8ce4dc672ee338fb1117d888eec444ee3363719b3b8cd7dc66eee337b719b9d8880ec440f62213b110fd8882dc673762237719b5b8cdfec443262fef916e3c8b70e45b6ee3387719c5b8ce0ec441f62217916d9b8cdbd403b5230169180f88693a4601661a229180948c06c4349522ffaa17d9786d7b45b8542f5040dad3868d9c34652300e918033868aa45ffce1a2e4012f180529004ac8025a300a108ac1),
      (17, 0x1b8cb4dc65bf61fb371989d87f7dc6556e32b37195db8cb2ec3ebf61f6771957b8cadec3eb7a261fd1309e8986)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0644
