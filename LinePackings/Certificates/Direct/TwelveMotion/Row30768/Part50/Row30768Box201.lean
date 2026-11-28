module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram8
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram9
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram23
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram30
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram37
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram42
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram57
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram64
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram77
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box201.box201_gram78

/-! # Motion replay on coherence interval 201
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box201_gram7 : Tree 12 := .split 32 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381873181958095a985b893985391539143 1 3 (33407514855311) box201_gram8 box201_gram9
private theorem box201_gram7_checked : box201_gram7.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram5_right = true :=
  Tree.checkToFrom_split_eq box201_gram7_run box201_gram7_left_eq box201_gram7_right_eq box201_gram8_checked box201_gram9_checked

def box201_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-143498629033074) box201_gram6 box201_gram7
private theorem box201_gram5_checked : box201_gram5.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram4_left = true :=
  Tree.checkToFrom_split_eq box201_gram5_run box201_gram5_left_eq box201_gram5_right_eq box201_gram6_checked box201_gram7_checked

def box201_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (39925236640976) box201_gram5 box201_gram12
private theorem box201_gram4_checked : box201_gram4.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram3_left = true :=
  Tree.checkToFrom_split_eq box201_gram4_run box201_gram4_left_eq box201_gram4_right_eq box201_gram5_checked box201_gram12_checked

def box201_gram15 : Tree 12 := .split 1 0x9853 1 3 (39925236640976) box201_gram16 box201_gram23
private theorem box201_gram15_checked : box201_gram15.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram3_right = true :=
  Tree.checkToFrom_split_eq box201_gram15_run box201_gram15_left_eq box201_gram15_right_eq box201_gram16_checked box201_gram23_checked

def box201_gram3 : Tree 12 := .split 0 0x0 3 5 (-135168271705108) box201_gram4 box201_gram15
private theorem box201_gram3_checked : box201_gram3.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram2_left = true :=
  Tree.checkToFrom_split_eq box201_gram3_run box201_gram3_left_eq box201_gram3_right_eq box201_gram4_checked box201_gram15_checked

def box201_gram2 : Tree 12 := .split 0 0x0 1 3 (52960680212306) box201_gram3 box201_gram30
private theorem box201_gram2_checked : box201_gram2.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram1_left = true :=
  Tree.checkToFrom_split_eq box201_gram2_run box201_gram2_left_eq box201_gram2_right_eq box201_gram3_checked box201_gram30_checked

def box201_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79031567354966) box201_gram2 box201_gram37
private theorem box201_gram1_checked : box201_gram1.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram0_left = true :=
  Tree.checkToFrom_split_eq box201_gram1_run box201_gram1_left_eq box201_gram1_right_eq box201_gram2_checked box201_gram37_checked

def box201_gram41 : Tree 12 := .split 1 0x6310 3 5 (-92523143955136) box201_gram42 box201_gram51
private theorem box201_gram41_checked : box201_gram41.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram40_left = true :=
  Tree.checkToFrom_split_eq box201_gram41_run box201_gram41_left_eq box201_gram41_right_eq box201_gram42_checked box201_gram51_checked

def box201_gram56 : Tree 12 := .split 2 0x63813281 3 5 (-92523143955136) box201_gram57 box201_gram64
private theorem box201_gram56_checked : box201_gram56.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram40_right = true :=
  Tree.checkToFrom_split_eq box201_gram56_run box201_gram56_left_eq box201_gram56_right_eq box201_gram57_checked box201_gram64_checked

def box201_gram40 : Tree 12 := .split 0 0x0 1 3 (69938978215291) box201_gram41 box201_gram56
private theorem box201_gram40_checked : box201_gram40.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram39_left = true :=
  Tree.checkToFrom_split_eq box201_gram40_run box201_gram40_left_eq box201_gram40_right_eq box201_gram41_checked box201_gram56_checked

def box201_gram39 : Tree 12 := .split 0 0x0 3 5 (-70645360326639) box201_gram40 box201_gram77
private theorem box201_gram39_checked : box201_gram39.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram38_left = true :=
  Tree.checkToFrom_split_eq box201_gram39_run box201_gram39_left_eq box201_gram39_right_eq box201_gram40_checked box201_gram77_checked

def box201_gram38 : Tree 12 := .split 0 0x0 1 3 (112988163360937) box201_gram39 box201_gram78
private theorem box201_gram38_checked : box201_gram38.checkToFrom (encodedSigns sides) (finish box201Bounds) box201_gram0_right = true :=
  Tree.checkToFrom_split_eq box201_gram38_run box201_gram38_left_eq box201_gram38_right_eq box201_gram39_checked box201_gram78_checked

def box201_gram0 : Tree 12 := .split 8 0x65a84097a18673943281759031909170 3 5 (-114400927583632) box201_gram1 box201_gram38
private theorem box201_gram0_checked : box201_gram0.checkToFrom (encodedSigns sides) (finish box201Bounds) box201Start = true :=
  Tree.checkToFrom_split_eq box201_gram0_run box201_gram0_left_eq box201_gram0_right_eq box201_gram1_checked box201_gram38_checked

def box201 : CoherenceTree 12 := .box box201_gram0

theorem box201_checked : box201.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box201Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box201Start_eq box201_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
