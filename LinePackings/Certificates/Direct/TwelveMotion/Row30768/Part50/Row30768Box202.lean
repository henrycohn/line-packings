module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram8
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram9
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram23
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram30
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram37
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram42
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram57
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram64
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram77
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box202.box202_gram78

/-! # Motion replay on coherence interval 202
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box202_gram7 : Tree 12 := .split 54 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154b8938493918398539153754391436381 1 3 (33468369673488) box202_gram8 box202_gram9
private theorem box202_gram7_checked : box202_gram7.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram5_right = true :=
  Tree.checkToFrom_split_eq box202_gram7_run box202_gram7_left_eq box202_gram7_right_eq box202_gram8_checked box202_gram9_checked

def box202_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143431548322057) box202_gram6 box202_gram7
private theorem box202_gram5_checked : box202_gram5.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram4_left = true :=
  Tree.checkToFrom_split_eq box202_gram5_run box202_gram5_left_eq box202_gram5_right_eq box202_gram6_checked box202_gram7_checked

def box202_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (39980146361430) box202_gram5 box202_gram12
private theorem box202_gram4_checked : box202_gram4.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram3_left = true :=
  Tree.checkToFrom_split_eq box202_gram4_run box202_gram4_left_eq box202_gram4_right_eq box202_gram5_checked box202_gram12_checked

def box202_gram15 : Tree 12 := .split 1 0x9853 1 3 (39980146361430) box202_gram16 box202_gram23
private theorem box202_gram15_checked : box202_gram15.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram3_right = true :=
  Tree.checkToFrom_split_eq box202_gram15_run box202_gram15_left_eq box202_gram15_right_eq box202_gram16_checked box202_gram23_checked

def box202_gram3 : Tree 12 := .split 0 0x0 3 5 (-135124016690916) box202_gram4 box202_gram15
private theorem box202_gram3_checked : box202_gram3.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram2_left = true :=
  Tree.checkToFrom_split_eq box202_gram3_run box202_gram3_left_eq box202_gram3_right_eq box202_gram4_checked box202_gram15_checked

def box202_gram2 : Tree 12 := .split 0 0x0 1 3 (53003699737315) box202_gram3 box202_gram30
private theorem box202_gram2_checked : box202_gram2.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram1_left = true :=
  Tree.checkToFrom_split_eq box202_gram2_run box202_gram2_left_eq box202_gram2_right_eq box202_gram3_checked box202_gram30_checked

def box202_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79050806489084) box202_gram2 box202_gram37
private theorem box202_gram1_checked : box202_gram1.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram0_left = true :=
  Tree.checkToFrom_split_eq box202_gram1_run box202_gram1_left_eq box202_gram1_right_eq box202_gram2_checked box202_gram37_checked

def box202_gram41 : Tree 12 := .split 1 0x6310 3 5 (-92543175256790) box202_gram42 box202_gram51
private theorem box202_gram41_checked : box202_gram41.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram40_left = true :=
  Tree.checkToFrom_split_eq box202_gram41_run box202_gram41_left_eq box202_gram41_right_eq box202_gram42_checked box202_gram51_checked

def box202_gram56 : Tree 12 := .split 2 0x63813281 3 5 (-92543175256790) box202_gram57 box202_gram64
private theorem box202_gram56_checked : box202_gram56.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram40_right = true :=
  Tree.checkToFrom_split_eq box202_gram56_run box202_gram56_left_eq box202_gram56_right_eq box202_gram57_checked box202_gram64_checked

def box202_gram40 : Tree 12 := .split 0 0x0 1 3 (69975053562283) box202_gram41 box202_gram56
private theorem box202_gram40_checked : box202_gram40.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram39_left = true :=
  Tree.checkToFrom_split_eq box202_gram40_run box202_gram40_left_eq box202_gram40_right_eq box202_gram41_checked box202_gram56_checked

def box202_gram39 : Tree 12 := .split 0 0x0 3 5 (-70680981166375) box202_gram40 box202_gram77
private theorem box202_gram39_checked : box202_gram39.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram38_left = true :=
  Tree.checkToFrom_split_eq box202_gram39_run box202_gram39_left_eq box202_gram39_right_eq box202_gram40_checked box202_gram77_checked

def box202_gram38 : Tree 12 := .split 0 0x0 1 3 (112993514139020) box202_gram39 box202_gram78
private theorem box202_gram38_checked : box202_gram38.checkToFrom (encodedSigns sides) (finish box202Bounds) box202_gram0_right = true :=
  Tree.checkToFrom_split_eq box202_gram38_run box202_gram38_left_eq box202_gram38_right_eq box202_gram39_checked box202_gram78_checked

def box202_gram0 : Tree 12 := .split 8 0x65a84097a18673943281759031909170 3 5 (-114405369347204) box202_gram1 box202_gram38
private theorem box202_gram0_checked : box202_gram0.checkToFrom (encodedSigns sides) (finish box202Bounds) box202Start = true :=
  Tree.checkToFrom_split_eq box202_gram0_run box202_gram0_left_eq box202_gram0_right_eq box202_gram1_checked box202_gram38_checked

def box202 : CoherenceTree 12 := .box box202_gram0

theorem box202_checked : box202.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box202Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box202Start_eq box202_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
