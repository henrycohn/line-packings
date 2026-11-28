module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram8
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram9
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram23
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram30
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram37
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram42
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram57
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram64
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram77
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box203.box203_gram78

/-! # Motion replay on coherence interval 203
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box203_gram7 : Tree 12 := .split 54 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b18681957154b89391839853915375439143 1 3 (33530960111499) box203_gram8 box203_gram9
private theorem box203_gram7_checked : box203_gram7.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram5_right = true :=
  Tree.checkToFrom_split_eq box203_gram7_run box203_gram7_left_eq box203_gram7_right_eq box203_gram8_checked box203_gram9_checked

def box203_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143358228324670) box203_gram6 box203_gram7
private theorem box203_gram5_checked : box203_gram5.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram4_left = true :=
  Tree.checkToFrom_split_eq box203_gram5_run box203_gram5_left_eq box203_gram5_right_eq box203_gram6_checked box203_gram7_checked

def box203_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (40038520087031) box203_gram5 box203_gram12
private theorem box203_gram4_checked : box203_gram4.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram3_left = true :=
  Tree.checkToFrom_split_eq box203_gram4_run box203_gram4_left_eq box203_gram4_right_eq box203_gram5_checked box203_gram12_checked

def box203_gram15 : Tree 12 := .split 1 0x9853 1 3 (40038520087031) box203_gram16 box203_gram23
private theorem box203_gram15_checked : box203_gram15.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram3_right = true :=
  Tree.checkToFrom_split_eq box203_gram15_run box203_gram15_left_eq box203_gram15_right_eq box203_gram16_checked box203_gram23_checked

def box203_gram3 : Tree 12 := .split 0 0x0 3 5 (-135066221845641) box203_gram4 box203_gram15
private theorem box203_gram3_checked : box203_gram3.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram2_left = true :=
  Tree.checkToFrom_split_eq box203_gram3_run box203_gram3_left_eq box203_gram3_right_eq box203_gram4_checked box203_gram15_checked

def box203_gram2 : Tree 12 := .split 0 0x0 1 3 (53053640038095) box203_gram3 box203_gram30
private theorem box203_gram2_checked : box203_gram2.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram1_left = true :=
  Tree.checkToFrom_split_eq box203_gram2_run box203_gram2_left_eq box203_gram2_right_eq box203_gram3_checked box203_gram30_checked

def box203_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79083879940223) box203_gram2 box203_gram37
private theorem box203_gram1_checked : box203_gram1.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram0_left = true :=
  Tree.checkToFrom_split_eq box203_gram1_run box203_gram1_left_eq box203_gram1_right_eq box203_gram2_checked box203_gram37_checked

def box203_gram41 : Tree 12 := .split 1 0x6310 3 5 (-92541286578188) box203_gram42 box203_gram51
private theorem box203_gram41_checked : box203_gram41.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram40_left = true :=
  Tree.checkToFrom_split_eq box203_gram41_run box203_gram41_left_eq box203_gram41_right_eq box203_gram42_checked box203_gram51_checked

def box203_gram56 : Tree 12 := .split 2 0x63813281 3 5 (-92541286578188) box203_gram57 box203_gram64
private theorem box203_gram56_checked : box203_gram56.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram40_right = true :=
  Tree.checkToFrom_split_eq box203_gram56_run box203_gram56_left_eq box203_gram56_right_eq box203_gram57_checked box203_gram64_checked

def box203_gram40 : Tree 12 := .split 0 0x0 1 3 (70011121529131) box203_gram41 box203_gram56
private theorem box203_gram40_checked : box203_gram40.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram39_left = true :=
  Tree.checkToFrom_split_eq box203_gram40_run box203_gram40_left_eq box203_gram40_right_eq box203_gram41_checked box203_gram56_checked

def box203_gram39 : Tree 12 := .split 0 0x0 3 5 (-70701991097448) box203_gram40 box203_gram77
private theorem box203_gram39_checked : box203_gram39.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram38_left = true :=
  Tree.checkToFrom_split_eq box203_gram39_run box203_gram39_left_eq box203_gram39_right_eq box203_gram40_checked box203_gram77_checked

def box203_gram38 : Tree 12 := .split 0 0x0 1 3 (112998842922294) box203_gram39 box203_gram78
private theorem box203_gram38_checked : box203_gram38.checkToFrom (encodedSigns sides) (finish box203Bounds) box203_gram0_right = true :=
  Tree.checkToFrom_split_eq box203_gram38_run box203_gram38_left_eq box203_gram38_right_eq box203_gram39_checked box203_gram78_checked

def box203_gram0 : Tree 12 := .split 8 0x65a84097a18673947590319091703250 3 5 (-114380582058927) box203_gram1 box203_gram38
private theorem box203_gram0_checked : box203_gram0.checkToFrom (encodedSigns sides) (finish box203Bounds) box203Start = true :=
  Tree.checkToFrom_split_eq box203_gram0_run box203_gram0_left_eq box203_gram0_right_eq box203_gram1_checked box203_gram38_checked

def box203 : CoherenceTree 12 := .box box203_gram0

theorem box203_checked : box203.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box203Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box203Start_eq box203_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
