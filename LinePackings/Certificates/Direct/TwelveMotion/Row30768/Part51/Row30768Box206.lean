module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram34
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram41
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram55
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram60
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram81
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.box206_gram82

/-! # Motion replay on coherence interval 206
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box206_gram9 : Tree 12 := .split 50 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a98594857154b893849391839853915375439143 1 3 (33718770207027) box206_gram10 box206_gram13
private theorem box206_gram9_checked : box206_gram9.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram5_right = true :=
  Tree.checkToFrom_split_eq box206_gram9_run box206_gram9_left_eq box206_gram9_right_eq box206_gram10_checked box206_gram13_checked

def box206_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143138101049079) box206_gram6 box206_gram9
private theorem box206_gram5_checked : box206_gram5.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram4_left = true :=
  Tree.checkToFrom_split_eq box206_gram5_run box206_gram5_left_eq box206_gram5_right_eq box206_gram6_checked box206_gram9_checked

def box206_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (40213675419661) box206_gram5 box206_gram16
private theorem box206_gram4_checked : box206_gram4.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram3_left = true :=
  Tree.checkToFrom_split_eq box206_gram4_run box206_gram4_left_eq box206_gram4_right_eq box206_gram5_checked box206_gram16_checked

def box206_gram19 : Tree 12 := .split 1 0x9853 1 3 (40213675419661) box206_gram20 box206_gram27
private theorem box206_gram19_checked : box206_gram19.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram3_right = true :=
  Tree.checkToFrom_split_eq box206_gram19_run box206_gram19_left_eq box206_gram19_right_eq box206_gram20_checked box206_gram27_checked

def box206_gram3 : Tree 12 := .split 0 0x0 3 5 (-134892672158232) box206_gram4 box206_gram19
private theorem box206_gram3_checked : box206_gram3.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram2_left = true :=
  Tree.checkToFrom_split_eq box206_gram3_run box206_gram3_left_eq box206_gram3_right_eq box206_gram4_checked box206_gram19_checked

def box206_gram2 : Tree 12 := .split 0 0x0 1 3 (53203485844928) box206_gram3 box206_gram34
private theorem box206_gram2_checked : box206_gram2.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram1_left = true :=
  Tree.checkToFrom_split_eq box206_gram2_run box206_gram2_left_eq box206_gram2_right_eq box206_gram3_checked box206_gram34_checked

def box206_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79183106695462) box206_gram2 box206_gram41
private theorem box206_gram1_checked : box206_gram1.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram0_left = true :=
  Tree.checkToFrom_split_eq box206_gram1_run box206_gram1_left_eq box206_gram1_right_eq box206_gram2_checked box206_gram41_checked

def box206_gram45 : Tree 12 := .split 2 0x73106310 3 5 (-92535516852445) box206_gram46 box206_gram55
private theorem box206_gram45_checked : box206_gram45.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram44_left = true :=
  Tree.checkToFrom_split_eq box206_gram45_run box206_gram45_left_eq box206_gram45_right_eq box206_gram46_checked box206_gram55_checked

def box206_gram44 : Tree 12 := .split 0 0x0 1 3 (70119280975429) box206_gram45 box206_gram60
private theorem box206_gram44_checked : box206_gram44.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram43_left = true :=
  Tree.checkToFrom_split_eq box206_gram44_run box206_gram44_left_eq box206_gram44_right_eq box206_gram45_checked box206_gram60_checked

def box206_gram43 : Tree 12 := .split 0 0x0 3 5 (-70764966233095) box206_gram44 box206_gram81
private theorem box206_gram43_checked : box206_gram43.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram42_left = true :=
  Tree.checkToFrom_split_eq box206_gram43_run box206_gram43_left_eq box206_gram43_right_eq box206_gram44_checked box206_gram81_checked

def box206_gram42 : Tree 12 := .split 0 0x0 1 3 (113014696956464) box206_gram43 box206_gram82
private theorem box206_gram42_checked : box206_gram42.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram0_right = true :=
  Tree.checkToFrom_split_eq box206_gram42_run box206_gram42_left_eq box206_gram42_right_eq box206_gram43_checked box206_gram82_checked

def box206_gram0 : Tree 12 := .split 8 0x65a84097a18673943281759031909170 3 5 (-114306067471795) box206_gram1 box206_gram42
private theorem box206_gram0_checked : box206_gram0.checkToFrom (encodedSigns sides) (finish box206Bounds) box206Start = true :=
  Tree.checkToFrom_split_eq box206_gram0_run box206_gram0_left_eq box206_gram0_right_eq box206_gram1_checked box206_gram42_checked

def box206 : CoherenceTree 12 := .box box206_gram0

theorem box206_checked : box206.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box206Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box206Start_eq box206_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
