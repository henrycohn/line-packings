module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram34
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram41
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram55
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram60
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram81
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box205.box205_gram82

/-! # Motion replay on coherence interval 205
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box205_gram9 : Tree 12 := .split 83 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a98594857154b893849391839853915375439143 1 3 (33656160378891) box205_gram10 box205_gram13
private theorem box205_gram9_checked : box205_gram9.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram5_right = true :=
  Tree.checkToFrom_split_eq box205_gram9_run box205_gram9_left_eq box205_gram9_right_eq box205_gram10_checked box205_gram13_checked

def box205_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143211504693959) box205_gram6 box205_gram9
private theorem box205_gram5_checked : box205_gram5.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram4_left = true :=
  Tree.checkToFrom_split_eq box205_gram5_run box205_gram5_left_eq box205_gram5_right_eq box205_gram6_checked box205_gram9_checked

def box205_gram4 : Tree 12 := .split 3 0xb3a5a0534053 1 3 (40155284617391) box205_gram5 box205_gram16
private theorem box205_gram4_checked : box205_gram4.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram3_left = true :=
  Tree.checkToFrom_split_eq box205_gram4_run box205_gram4_left_eq box205_gram4_right_eq box205_gram5_checked box205_gram16_checked

def box205_gram19 : Tree 12 := .split 1 0x9853 1 3 (40155284617391) box205_gram20 box205_gram27
private theorem box205_gram19_checked : box205_gram19.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram3_right = true :=
  Tree.checkToFrom_split_eq box205_gram19_run box205_gram19_left_eq box205_gram19_right_eq box205_gram20_checked box205_gram27_checked

def box205_gram3 : Tree 12 := .split 0 0x0 3 5 (-134950549588973) box205_gram4 box205_gram19
private theorem box205_gram3_checked : box205_gram3.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram2_left = true :=
  Tree.checkToFrom_split_eq box205_gram3_run box205_gram3_left_eq box205_gram3_right_eq box205_gram4_checked box205_gram19_checked

def box205_gram2 : Tree 12 := .split 0 0x0 1 3 (53153533094391) box205_gram3 box205_gram34
private theorem box205_gram2_checked : box205_gram2.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram1_left = true :=
  Tree.checkToFrom_split_eq box205_gram2_run box205_gram2_left_eq box205_gram2_right_eq box205_gram3_checked box205_gram34_checked

def box205_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79150030048390) box205_gram2 box205_gram41
private theorem box205_gram1_checked : box205_gram1.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram0_left = true :=
  Tree.checkToFrom_split_eq box205_gram1_run box205_gram1_left_eq box205_gram1_right_eq box205_gram2_checked box205_gram41_checked

def box205_gram45 : Tree 12 := .split 2 0x73106310 3 5 (-92537457388585) box205_gram46 box205_gram55
private theorem box205_gram45_checked : box205_gram45.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram44_left = true :=
  Tree.checkToFrom_split_eq box205_gram45_run box205_gram45_left_eq box205_gram45_right_eq box205_gram46_checked box205_gram55_checked

def box205_gram44 : Tree 12 := .split 0 0x0 1 3 (70083235253090) box205_gram45 box205_gram60
private theorem box205_gram44_checked : box205_gram44.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram43_left = true :=
  Tree.checkToFrom_split_eq box205_gram44_run box205_gram44_left_eq box205_gram44_right_eq box205_gram45_checked box205_gram60_checked

def box205_gram43 : Tree 12 := .split 0 0x0 3 5 (-70743983639187) box205_gram44 box205_gram81
private theorem box205_gram43_checked : box205_gram43.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram42_left = true :=
  Tree.checkToFrom_split_eq box205_gram43_run box205_gram43_left_eq box205_gram43_right_eq box205_gram44_checked box205_gram81_checked

def box205_gram42 : Tree 12 := .split 0 0x0 1 3 (113009434365788) box205_gram43 box205_gram82
private theorem box205_gram42_checked : box205_gram42.checkToFrom (encodedSigns sides) (finish box205Bounds) box205_gram0_right = true :=
  Tree.checkToFrom_split_eq box205_gram42_run box205_gram42_left_eq box205_gram42_right_eq box205_gram43_checked box205_gram82_checked

def box205_gram0 : Tree 12 := .split 8 0x65a84097a18673943281759031909170 3 5 (-114330931137982) box205_gram1 box205_gram42
private theorem box205_gram0_checked : box205_gram0.checkToFrom (encodedSigns sides) (finish box205Bounds) box205Start = true :=
  Tree.checkToFrom_split_eq box205_gram0_run box205_gram0_left_eq box205_gram0_right_eq box205_gram1_checked box205_gram42_checked

def box205 : CoherenceTree 12 := .box box205_gram0

theorem box205_checked : box205.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box205Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box205Start_eq box205_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
