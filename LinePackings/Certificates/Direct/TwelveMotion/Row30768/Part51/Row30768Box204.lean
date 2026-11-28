module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram18
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram25
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram32
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram39
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram44
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram53
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram58
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram79
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box204.box204_gram80

/-! # Motion replay on coherence interval 204
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box204_gram9 : Tree 12 := .split 74 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b1868195a9857154b8939853915375439143 1 3 (33593557013509) box204_gram10 box204_gram11
private theorem box204_gram9_checked : box204_gram9.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram5_right = true :=
  Tree.checkToFrom_split_eq box204_gram9_run box204_gram9_left_eq box204_gram9_right_eq box204_gram10_checked box204_gram11_checked

def box204_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143284880450557) box204_gram6 box204_gram9
private theorem box204_gram5_checked : box204_gram5.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram4_left = true :=
  Tree.checkToFrom_split_eq box204_gram5_run box204_gram5_left_eq box204_gram5_right_eq box204_gram6_checked box204_gram9_checked

def box204_gram4 : Tree 12 := .split 3 0xb3a5a0534053 1 3 (40096899506101) box204_gram5 box204_gram14
private theorem box204_gram4_checked : box204_gram4.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram3_left = true :=
  Tree.checkToFrom_split_eq box204_gram4_run box204_gram4_left_eq box204_gram4_right_eq box204_gram5_checked box204_gram14_checked

def box204_gram17 : Tree 12 := .split 1 0x9853 1 3 (40096899506101) box204_gram18 box204_gram25
private theorem box204_gram17_checked : box204_gram17.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram3_right = true :=
  Tree.checkToFrom_split_eq box204_gram17_run box204_gram17_left_eq box204_gram17_right_eq box204_gram18_checked box204_gram25_checked

def box204_gram3 : Tree 12 := .split 0 0x0 3 5 (-135008399481543) box204_gram4 box204_gram17
private theorem box204_gram3_checked : box204_gram3.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram2_left = true :=
  Tree.checkToFrom_split_eq box204_gram3_run box204_gram3_left_eq box204_gram3_right_eq box204_gram4_checked box204_gram17_checked

def box204_gram2 : Tree 12 := .split 0 0x0 1 3 (53103584491284) box204_gram3 box204_gram32
private theorem box204_gram2_checked : box204_gram2.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram1_left = true :=
  Tree.checkToFrom_split_eq box204_gram2_run box204_gram2_left_eq box204_gram2_right_eq box204_gram3_checked box204_gram32_checked

def box204_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79116954461650) box204_gram2 box204_gram39
private theorem box204_gram1_checked : box204_gram1.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram0_left = true :=
  Tree.checkToFrom_split_eq box204_gram1_run box204_gram1_left_eq box204_gram1_right_eq box204_gram2_checked box204_gram39_checked

def box204_gram43 : Tree 12 := .split 2 0x73106310 3 5 (-92539380626302) box204_gram44 box204_gram53
private theorem box204_gram43_checked : box204_gram43.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram42_left = true :=
  Tree.checkToFrom_split_eq box204_gram43_run box204_gram43_left_eq box204_gram43_right_eq box204_gram44_checked box204_gram53_checked

def box204_gram42 : Tree 12 := .split 0 0x0 1 3 (70047182098520) box204_gram43 box204_gram58
private theorem box204_gram42_checked : box204_gram42.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram41_left = true :=
  Tree.checkToFrom_split_eq box204_gram42_run box204_gram42_left_eq box204_gram42_right_eq box204_gram43_checked box204_gram58_checked

def box204_gram41 : Tree 12 := .split 0 0x0 3 5 (-70722991924507) box204_gram42 box204_gram79
private theorem box204_gram41_checked : box204_gram41.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram40_left = true :=
  Tree.checkToFrom_split_eq box204_gram41_run box204_gram41_left_eq box204_gram41_right_eq box204_gram42_checked box204_gram79_checked

def box204_gram40 : Tree 12 := .split 0 0x0 1 3 (113004149676122) box204_gram41 box204_gram80
private theorem box204_gram40_checked : box204_gram40.checkToFrom (encodedSigns sides) (finish box204Bounds) box204_gram0_right = true :=
  Tree.checkToFrom_split_eq box204_gram40_run box204_gram40_left_eq box204_gram40_right_eq box204_gram41_checked box204_gram80_checked

def box204_gram0 : Tree 12 := .split 8 0x65a84097a18673943281759031909170 3 5 (-114355769328096) box204_gram1 box204_gram40
private theorem box204_gram0_checked : box204_gram0.checkToFrom (encodedSigns sides) (finish box204Bounds) box204Start = true :=
  Tree.checkToFrom_split_eq box204_gram0_run box204_gram0_left_eq box204_gram0_right_eq box204_gram1_checked box204_gram40_checked

def box204 : CoherenceTree 12 := .box box204_gram0

theorem box204_checked : box204.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box204Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box204Start_eq box204_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
