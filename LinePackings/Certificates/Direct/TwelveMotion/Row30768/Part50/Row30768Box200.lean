module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram8
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram9
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram21
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram28
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram35
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram40
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram49
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram55
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram62
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram75
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.box200_gram76

/-! # Motion replay on coherence interval 200
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box200_gram7 : Tree 12 := .split 54 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b89196817381638187318431b1868195b8939183985391539143 1 3 (33346671346657) box200_gram8 box200_gram9
private theorem box200_gram7_checked : box200_gram7.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram5_right = true :=
  Tree.checkToFrom_split_eq box200_gram7_run box200_gram7_left_eq box200_gram7_right_eq box200_gram8_checked box200_gram9_checked

def box200_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143565659859088) box200_gram6 box200_gram7
private theorem box200_gram5_checked : box200_gram5.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram4_left = true :=
  Tree.checkToFrom_split_eq box200_gram5_run box200_gram5_left_eq box200_gram5_right_eq box200_gram6_checked box200_gram7_checked

def box200_gram4 : Tree 12 := .split 5 0xb3a59283a153a0534053 1 3 (39870342305041) box200_gram5 box200_gram12
private theorem box200_gram4_checked : box200_gram4.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram3_left = true :=
  Tree.checkToFrom_split_eq box200_gram4_run box200_gram4_left_eq box200_gram4_right_eq box200_gram5_checked box200_gram12_checked

def box200_gram15 : Tree 12 := .split 1 0x9853 1 3 (39870342305041) box200_gram16 box200_gram21
private theorem box200_gram15_checked : box200_gram15.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram3_right = true :=
  Tree.checkToFrom_split_eq box200_gram15_run box200_gram15_left_eq box200_gram15_right_eq box200_gram16_checked box200_gram21_checked

def box200_gram3 : Tree 12 := .split 0 0x0 3 5 (-135212452500435) box200_gram4 box200_gram15
private theorem box200_gram3_checked : box200_gram3.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram2_left = true :=
  Tree.checkToFrom_split_eq box200_gram3_run box200_gram3_left_eq box200_gram3_right_eq box200_gram4_checked box200_gram15_checked

def box200_gram2 : Tree 12 := .split 0 0x0 1 3 (52917684221809) box200_gram3 box200_gram28
private theorem box200_gram2_checked : box200_gram2.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram1_left = true :=
  Tree.checkToFrom_split_eq box200_gram2_run box200_gram2_left_eq box200_gram2_right_eq box200_gram3_checked box200_gram28_checked

def box200_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79012368055345) box200_gram2 box200_gram35
private theorem box200_gram1_checked : box200_gram1.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram0_left = true :=
  Tree.checkToFrom_split_eq box200_gram1_run box200_gram1_left_eq box200_gram1_right_eq box200_gram2_checked box200_gram35_checked

def box200_gram39 : Tree 12 := .split 1 0x6310 3 5 (-92503021306652) box200_gram40 box200_gram49
private theorem box200_gram39_checked : box200_gram39.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram38_left = true :=
  Tree.checkToFrom_split_eq box200_gram39_run box200_gram39_left_eq box200_gram39_right_eq box200_gram40_checked box200_gram49_checked

def box200_gram54 : Tree 12 := .split 2 0x63813281 3 5 (-92503021306652) box200_gram55 box200_gram62
private theorem box200_gram54_checked : box200_gram54.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram38_right = true :=
  Tree.checkToFrom_split_eq box200_gram54_run box200_gram54_left_eq box200_gram54_right_eq box200_gram55_checked box200_gram62_checked

def box200_gram38 : Tree 12 := .split 0 0x0 1 3 (69902895505425) box200_gram39 box200_gram54
private theorem box200_gram38_checked : box200_gram38.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram37_left = true :=
  Tree.checkToFrom_split_eq box200_gram38_run box200_gram38_left_eq box200_gram38_right_eq box200_gram39_checked box200_gram54_checked

def box200_gram37 : Tree 12 := .split 0 0x0 3 5 (-70609681000526) box200_gram38 box200_gram75
private theorem box200_gram37_checked : box200_gram37.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram36_left = true :=
  Tree.checkToFrom_split_eq box200_gram37_run box200_gram37_left_eq box200_gram37_right_eq box200_gram38_checked box200_gram75_checked

def box200_gram36 : Tree 12 := .split 0 0x0 1 3 (112982790622576) box200_gram37 box200_gram76
private theorem box200_gram36_checked : box200_gram36.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram0_right = true :=
  Tree.checkToFrom_split_eq box200_gram36_run box200_gram36_left_eq box200_gram36_right_eq box200_gram37_checked box200_gram76_checked

def box200_gram0 : Tree 12 := .split 8 0x65a84097a18673943281759031909170 3 5 (-114396361612778) box200_gram1 box200_gram36
private theorem box200_gram0_checked : box200_gram0.checkToFrom (encodedSigns sides) (finish box200Bounds) box200Start = true :=
  Tree.checkToFrom_split_eq box200_gram0_run box200_gram0_left_eq box200_gram0_right_eq box200_gram1_checked box200_gram36_checked

def box200 : CoherenceTree 12 := .box box200_gram0

theorem box200_checked : box200.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box200Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box200Start_eq box200_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
