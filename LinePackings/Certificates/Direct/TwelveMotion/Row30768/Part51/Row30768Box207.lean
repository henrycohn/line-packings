module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram34
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram41
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram55
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram61
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram68
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram81
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box207.box207_gram82

/-! # Motion replay on coherence interval 207
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box207_gram9 : Tree 12 := .split 52 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a98594857154b893849391839853915375439143 1 3 (33781386497289) box207_gram10 box207_gram13
private theorem box207_gram9_checked : box207_gram9.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram5_right = true :=
  Tree.checkToFrom_split_eq box207_gram9_run box207_gram9_left_eq box207_gram9_right_eq box207_gram10_checked box207_gram13_checked

def box207_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143064669510148) box207_gram6 box207_gram9
private theorem box207_gram5_checked : box207_gram5.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram4_left = true :=
  Tree.checkToFrom_split_eq box207_gram5_run box207_gram5_left_eq box207_gram5_right_eq box207_gram6_checked box207_gram9_checked

def box207_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (40272071911658) box207_gram5 box207_gram16
private theorem box207_gram4_checked : box207_gram4.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram3_left = true :=
  Tree.checkToFrom_split_eq box207_gram4_run box207_gram4_left_eq box207_gram4_right_eq box207_gram5_checked box207_gram16_checked

def box207_gram19 : Tree 12 := .split 1 0x9853 1 3 (40272071911658) box207_gram20 box207_gram27
private theorem box207_gram19_checked : box207_gram19.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram3_right = true :=
  Tree.checkToFrom_split_eq box207_gram19_run box207_gram19_left_eq box207_gram19_right_eq box207_gram20_checked box207_gram27_checked

def box207_gram3 : Tree 12 := .split 0 0x0 3 5 (-134834767179637) box207_gram4 box207_gram19
private theorem box207_gram3_checked : box207_gram3.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram2_left = true :=
  Tree.checkToFrom_split_eq box207_gram3_run box207_gram3_left_eq box207_gram3_right_eq box207_gram4_checked box207_gram19_checked

def box207_gram2 : Tree 12 := .split 0 0x0 1 3 (53253442740396) box207_gram3 box207_gram34
private theorem box207_gram2_checked : box207_gram2.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram1_left = true :=
  Tree.checkToFrom_split_eq box207_gram2_run box207_gram2_left_eq box207_gram2_right_eq box207_gram3_checked box207_gram34_checked

def box207_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79216184397873) box207_gram2 box207_gram41
private theorem box207_gram1_checked : box207_gram1.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram0_left = true :=
  Tree.checkToFrom_split_eq box207_gram1_run box207_gram1_left_eq box207_gram1_right_eq box207_gram2_checked box207_gram41_checked

def box207_gram45 : Tree 12 := .split 2 0x73106310 3 5 (-92533559005282) box207_gram46 box207_gram55
private theorem box207_gram45_checked : box207_gram45.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram44_left = true :=
  Tree.checkToFrom_split_eq box207_gram45_run box207_gram45_left_eq box207_gram45_right_eq box207_gram46_checked box207_gram55_checked

def box207_gram60 : Tree 12 := .split 2 0x63813281 3 5 (-92533559005282) box207_gram61 box207_gram68
private theorem box207_gram60_checked : box207_gram60.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram44_right = true :=
  Tree.checkToFrom_split_eq box207_gram60_run box207_gram60_left_eq box207_gram60_right_eq box207_gram61_checked box207_gram68_checked

def box207_gram44 : Tree 12 := .split 0 0x0 1 3 (70155319248082) box207_gram45 box207_gram60
private theorem box207_gram44_checked : box207_gram44.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram43_left = true :=
  Tree.checkToFrom_split_eq box207_gram44_run box207_gram44_left_eq box207_gram44_right_eq box207_gram45_checked box207_gram60_checked

def box207_gram43 : Tree 12 := .split 0 0x0 3 5 (-70785939697828) box207_gram44 box207_gram81
private theorem box207_gram43_checked : box207_gram43.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram42_left = true :=
  Tree.checkToFrom_split_eq box207_gram43_run box207_gram43_left_eq box207_gram43_right_eq box207_gram44_checked box207_gram81_checked

def box207_gram42 : Tree 12 := .split 0 0x0 1 3 (113019937413244) box207_gram43 box207_gram82
private theorem box207_gram42_checked : box207_gram42.checkToFrom (encodedSigns sides) (finish box207Bounds) box207_gram0_right = true :=
  Tree.checkToFrom_split_eq box207_gram42_run box207_gram42_left_eq box207_gram42_right_eq box207_gram43_checked box207_gram82_checked

def box207_gram0 : Tree 12 := .split 9 0x65a8409784a6a18673943281759031909170 3 5 (-114281178312735) box207_gram1 box207_gram42
private theorem box207_gram0_checked : box207_gram0.checkToFrom (encodedSigns sides) (finish box207Bounds) box207Start = true :=
  Tree.checkToFrom_split_eq box207_gram0_run box207_gram0_left_eq box207_gram0_right_eq box207_gram1_checked box207_gram42_checked

def box207 : CoherenceTree 12 := .box box207_gram0

theorem box207_checked : box207.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box207Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box207Start_eq box207_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
