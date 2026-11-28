module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram45
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram50
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram59
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram67
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram74
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram87
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box210.box210_gram88

/-! # Motion replay on coherence interval 210
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box210_gram9 : Tree 12 := .split 36 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a8938493918390837143738163818731843181958095a985b8939183985391539143 1 3 (33969274134583) box210_gram10 box210_gram13
private theorem box210_gram9_checked : box210_gram9.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram5_right = true :=
  Tree.checkToFrom_split_eq box210_gram9_run box210_gram9_left_eq box210_gram9_right_eq box210_gram10_checked box210_gram13_checked

def box210_gram5 : Tree 12 := .split 4 0x4351534150417310 3 5 (-142844207470915) box210_gram6 box210_gram9
private theorem box210_gram5_checked : box210_gram5.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram4_left = true :=
  Tree.checkToFrom_split_eq box210_gram5_run box210_gram5_left_eq box210_gram5_right_eq box210_gram6_checked box210_gram9_checked

def box210_gram4 : Tree 12 := .split 3 0xa153a0534053 1 3 (40447295513517) box210_gram5 box210_gram16
private theorem box210_gram4_checked : box210_gram4.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram3_left = true :=
  Tree.checkToFrom_split_eq box210_gram4_run box210_gram4_left_eq box210_gram4_right_eq box210_gram5_checked box210_gram16_checked

def box210_gram19 : Tree 12 := .split 1 0x9853 1 3 (40447295513517) box210_gram20 box210_gram27
private theorem box210_gram19_checked : box210_gram19.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram3_right = true :=
  Tree.checkToFrom_split_eq box210_gram19_run box210_gram19_left_eq box210_gram19_right_eq box210_gram20_checked box210_gram27_checked

def box210_gram3 : Tree 12 := .split 0 0x0 3 5 (-134660886859358) box210_gram4 box210_gram19
private theorem box210_gram3_checked : box210_gram3.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram2_left = true :=
  Tree.checkToFrom_split_eq box210_gram3_run box210_gram3_left_eq box210_gram3_right_eq box210_gram4_checked box210_gram19_checked

def box210_gram2 : Tree 12 := .split 0 0x0 1 3 (53403338271384) box210_gram3 box210_gram36
private theorem box210_gram2_checked : box210_gram2.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram1_left = true :=
  Tree.checkToFrom_split_eq box210_gram2_run box210_gram2_left_eq box210_gram2_right_eq box210_gram3_checked box210_gram36_checked

def box210_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79315423787119) box210_gram2 box210_gram45
private theorem box210_gram1_checked : box210_gram1.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram0_left = true :=
  Tree.checkToFrom_split_eq box210_gram1_run box210_gram1_left_eq box210_gram1_right_eq box210_gram2_checked box210_gram45_checked

def box210_gram49 : Tree 12 := .split 2 0x73106310 3 5 (-92527581471084) box210_gram50 box210_gram59
private theorem box210_gram49_checked : box210_gram49.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram48_left = true :=
  Tree.checkToFrom_split_eq box210_gram49_run box210_gram49_left_eq box210_gram49_right_eq box210_gram50_checked box210_gram59_checked

def box210_gram66 : Tree 12 := .split 2 0x63813281 3 5 (-92527581471084) box210_gram67 box210_gram74
private theorem box210_gram66_checked : box210_gram66.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram48_right = true :=
  Tree.checkToFrom_split_eq box210_gram66_run box210_gram66_left_eq box210_gram66_right_eq box210_gram67_checked box210_gram74_checked

def box210_gram48 : Tree 12 := .split 0 0x0 1 3 (70263389192641) box210_gram49 box210_gram66
private theorem box210_gram48_checked : box210_gram48.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram47_left = true :=
  Tree.checkToFrom_split_eq box210_gram48_run box210_gram48_left_eq box210_gram48_right_eq box210_gram49_checked box210_gram66_checked

def box210_gram47 : Tree 12 := .split 0 0x0 3 5 (-70848805232606) box210_gram48 box210_gram87
private theorem box210_gram47_checked : box210_gram47.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram46_left = true :=
  Tree.checkToFrom_split_eq box210_gram47_run box210_gram47_left_eq box210_gram47_right_eq box210_gram48_checked box210_gram87_checked

def box210_gram46 : Tree 12 := .split 0 0x0 1 3 (113035525629633) box210_gram47 box210_gram88
private theorem box210_gram46_checked : box210_gram46.checkToFrom (encodedSigns sides) (finish box210Bounds) box210_gram0_right = true :=
  Tree.checkToFrom_split_eq box210_gram46_run box210_gram46_left_eq box210_gram46_right_eq box210_gram47_checked box210_gram88_checked

def box210_gram0 : Tree 12 := .split 9 0x65a8409784a6a18673943281759031909170 3 5 (-114206357709562) box210_gram1 box210_gram46
private theorem box210_gram0_checked : box210_gram0.checkToFrom (encodedSigns sides) (finish box210Bounds) box210Start = true :=
  Tree.checkToFrom_split_eq box210_gram0_run box210_gram0_left_eq box210_gram0_right_eq box210_gram1_checked box210_gram46_checked

def box210 : CoherenceTree 12 := .box box210_gram0

theorem box210_checked : box210.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box210Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box210Start_eq box210_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
