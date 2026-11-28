module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram43
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram48
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram57
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram65
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram72
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram85
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box209.box209_gram86

/-! # Motion replay on coherence interval 209
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box209_gram9 : Tree 12 := .split 62 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b186819580957154b89391839853915375439143 1 3 (33906638461691) box209_gram10 box209_gram13
private theorem box209_gram9_checked : box209_gram9.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram5_right = true :=
  Tree.checkToFrom_split_eq box209_gram9_run box209_gram9_left_eq box209_gram9_right_eq box209_gram10_checked box209_gram13_checked

def box209_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-142917722726882) box209_gram6 box209_gram9
private theorem box209_gram5_checked : box209_gram5.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram4_left = true :=
  Tree.checkToFrom_split_eq box209_gram5_run box209_gram5_left_eq box209_gram5_right_eq box209_gram6_checked box209_gram9_checked

def box209_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (40388881959837) box209_gram5 box209_gram16
private theorem box209_gram4_checked : box209_gram4.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram3_left = true :=
  Tree.checkToFrom_split_eq box209_gram4_run box209_gram4_left_eq box209_gram4_right_eq box209_gram5_checked box209_gram16_checked

def box209_gram19 : Tree 12 := .split 1 0x9853 1 3 (40388881959837) box209_gram20 box209_gram27
private theorem box209_gram19_checked : box209_gram19.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram3_right = true :=
  Tree.checkToFrom_split_eq box209_gram19_run box209_gram19_left_eq box209_gram19_right_eq box209_gram20_checked box209_gram27_checked

def box209_gram3 : Tree 12 := .split 0 0x0 3 5 (-134718874539953) box209_gram4 box209_gram19
private theorem box209_gram3_checked : box209_gram3.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram2_left = true :=
  Tree.checkToFrom_split_eq box209_gram3_run box209_gram3_left_eq box209_gram3_right_eq box209_gram4_checked box209_gram19_checked

def box209_gram2 : Tree 12 := .split 0 0x0 1 3 (53353368956128) box209_gram3 box209_gram36
private theorem box209_gram2_checked : box209_gram2.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram1_left = true :=
  Tree.checkToFrom_split_eq box209_gram2_run box209_gram2_left_eq box209_gram2_right_eq box209_gram3_checked box209_gram36_checked

def box209_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79282342948711) box209_gram2 box209_gram43
private theorem box209_gram1_checked : box209_gram1.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram0_left = true :=
  Tree.checkToFrom_split_eq box209_gram1_run box209_gram1_left_eq box209_gram1_right_eq box209_gram2_checked box209_gram43_checked

def box209_gram47 : Tree 12 := .split 2 0x73106310 3 5 (-92529591327284) box209_gram48 box209_gram57
private theorem box209_gram47_checked : box209_gram47.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram46_left = true :=
  Tree.checkToFrom_split_eq box209_gram47_run box209_gram47_left_eq box209_gram47_right_eq box209_gram48_checked box209_gram57_checked

def box209_gram64 : Tree 12 := .split 2 0x63813281 3 5 (-92529591327284) box209_gram65 box209_gram72
private theorem box209_gram64_checked : box209_gram64.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram46_right = true :=
  Tree.checkToFrom_split_eq box209_gram64_run box209_gram64_left_eq box209_gram64_right_eq box209_gram65_checked box209_gram72_checked

def box209_gram46 : Tree 12 := .split 0 0x0 1 3 (70227373374263) box209_gram47 box209_gram64
private theorem box209_gram46_checked : box209_gram46.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram45_left = true :=
  Tree.checkToFrom_split_eq box209_gram46_run box209_gram46_left_eq box209_gram46_right_eq box209_gram47_checked box209_gram64_checked

def box209_gram45 : Tree 12 := .split 0 0x0 3 5 (-70827859206038) box209_gram46 box209_gram85
private theorem box209_gram45_checked : box209_gram45.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram44_left = true :=
  Tree.checkToFrom_split_eq box209_gram45_run box209_gram45_left_eq box209_gram45_right_eq box209_gram46_checked box209_gram85_checked

def box209_gram44 : Tree 12 := .split 0 0x0 1 3 (113030351784980) box209_gram45 box209_gram86
private theorem box209_gram44_checked : box209_gram44.checkToFrom (encodedSigns sides) (finish box209Bounds) box209_gram0_right = true :=
  Tree.checkToFrom_split_eq box209_gram44_run box209_gram44_left_eq box209_gram44_right_eq box209_gram45_checked box209_gram86_checked

def box209_gram0 : Tree 12 := .split 9 0x65a8409784a6a18673943281759031909170 3 5 (-114231323448529) box209_gram1 box209_gram44
private theorem box209_gram0_checked : box209_gram0.checkToFrom (encodedSigns sides) (finish box209Bounds) box209Start = true :=
  Tree.checkToFrom_split_eq box209_gram0_run box209_gram0_left_eq box209_gram0_right_eq box209_gram1_checked box209_gram44_checked

def box209 : CoherenceTree 12 := .box box209_gram0

theorem box209_checked : box209.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box209Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box209Start_eq box209_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
