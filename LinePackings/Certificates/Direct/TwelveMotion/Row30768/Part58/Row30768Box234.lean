module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram18
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram22
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram23
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram24
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram30
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram31
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram38
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram43
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram55
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram61
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram64
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram75
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram83
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram94
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram113
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part58.Row30768Box234.box234_gram114

/-! # Motion replay on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box234_gram12 : Tree 12 := .split 36 0x7082867273816381873176318431b03180314097b18681957154b893918390838053867273816381b371b07150418731763175317590819571549183908363814351753140317310 3 5 (-137166168111791) box234_gram13 box234_gram16
private theorem box234_gram12_checked : box234_gram12.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram11_left = true :=
  Tree.checkToFrom_split_eq box234_gram12_run box234_gram12_left_eq box234_gram12_right_eq box234_gram13_checked box234_gram16_checked

def box234_gram21 : Tree 12 := .split 327 0x4297b186b0a573946394a57492647154215470828672b89196816381b0717631643197b08790b5907590a73052a84297b186b0a573946394a574a26492647154a893a95370828672b891968173816381b071763197b08790b5907590a730a230a6b84297b186b0a5819573946394a5747154a89392839183a95370828672b891968173816381b871b071763197b08790b59075903280a730b186b0a5a985948573946394a5747154908370828672b891968173816381b871b0718451763184316431803197b08790b5907590a730b186b0a58195948573946394a574926471549183908370828672b891968173816381b871b071763184316431803197b08790b5907590a7304297b186b0a58195948573946394a574926471549183908370828672b891968173816381b871b071845176316431803197b08790b5907590a7304297b186b0a58195948573946394a5747154a89392839183908370828672b891968173816381b871b0718451763184316431803197b08790b5907590a730b186b0a581958095a985948573946394a57471549183908370828672b891968173816381b871b071845176316431803197b08790b59075903280a730b186b0a5819580959485a7b473946394a57471549183908370828672b891968173816381b871b071b4518451763184316431803197b08790b5907590a730b186819580959485639471549183908370828672b891968173816381b871b0718451763184316431803197b087907590b186819580959485639460947154a8939183908370828672b891968173816381b871b071845176318431803197b08790759092503250b18681958095a98594857154849391839083985391538053764370828672b89173816381b0717631503197b087907590 1 3 (38662695005447) box234_gram22 box234_gram23
private theorem box234_gram21_checked : box234_gram21.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram17_right = true :=
  Tree.checkToFrom_split_eq box234_gram21_run box234_gram21_left_eq box234_gram21_right_eq box234_gram22_checked box234_gram23_checked

def box234_gram17 : Tree 12 := .split 76 0xb1867154764370828672b89173816381b0717631643197b087907590b1867154764370828672b89173816381b871b0717631643197b087907590715491839083803197b07590b0a581959183908376437082867273816381b071a54176318431643180318790b590a186b8a5b0a581957154918390838031b590759050318195b0a391839083a153754370826381b0714351504187314031 3 5 (-137166168111791) box234_gram18 box234_gram21
private theorem box234_gram17_checked : box234_gram17.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram11_right = true :=
  Tree.checkToFrom_split_eq box234_gram17_run box234_gram17_left_eq box234_gram17_right_eq box234_gram18_checked box234_gram21_checked

def box234_gram11 : Tree 12 := .split 7 0x8053409780959485504184939853 1 3 (35474466711535) box234_gram12 box234_gram17
private theorem box234_gram11_checked : box234_gram11.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram5_right = true :=
  Tree.checkToFrom_split_eq box234_gram11_run box234_gram11_left_eq box234_gram11_right_eq box234_gram12_checked box234_gram17_checked

def box234_gram5 : Tree 12 := .split 3 0x534140317310 3 5 (-141071452558667) box234_gram6 box234_gram11
private theorem box234_gram5_checked : box234_gram5.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram4_left = true :=
  Tree.checkToFrom_split_eq box234_gram5_run box234_gram5_left_eq box234_gram5_right_eq box234_gram6_checked box234_gram11_checked

def box234_gram4 : Tree 12 := .split 2 0xa0534053 1 3 (41850923299360) box234_gram5 box234_gram24
private theorem box234_gram4_checked : box234_gram4.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram3_left = true :=
  Tree.checkToFrom_split_eq box234_gram4_run box234_gram4_left_eq box234_gram4_right_eq box234_gram5_checked box234_gram24_checked

def box234_gram29 : Tree 12 := .split 68 0x4097b1868195715491839083805370828672b89173816381504187317631753197b075904097b186819571549183908380538672b07150417631753197b04097b186b89173816381b07197b0b1868195b89391838672b371b07187317631b0319170b18681957154b8939183708273816381b3717590b3a581958095918390839853a153a0538053 1 3 (35474466711535) box234_gram30 box234_gram31
private theorem box234_gram29_checked : box234_gram29.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram28_left = true :=
  Tree.checkToFrom_split_eq box234_gram29_run box234_gram29_left_eq box234_gram29_right_eq box234_gram30_checked box234_gram31_checked

def box234_gram28 : Tree 12 := .split 68 0x43a6b1868195a964715496839183867273816381b871763175316431917043a6b1868195715491837082867273816381945187317631753164318031917043a6819591837381638181957154918370828672763175316431819571549183738163818731753181959183759081957154b89391839083805350417531403180954351504140317310 3 5 (-123430177939870) box234_gram29 box234_gram36
private theorem box234_gram28_checked : box234_gram28.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram27_left = true :=
  Tree.checkToFrom_split_eq box234_gram28_run box234_gram28_left_eq box234_gram28_right_eq box234_gram29_checked box234_gram36_checked

def box234_gram37 : Tree 12 := .split 2 0x50414031 3 5 (-123430177939870) box234_gram38 box234_gram43
private theorem box234_gram37_checked : box234_gram37.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram27_right = true :=
  Tree.checkToFrom_split_eq box234_gram37_run box234_gram37_left_eq box234_gram37_right_eq box234_gram38_checked box234_gram43_checked

def box234_gram27 : Tree 12 := .split 1 0x9853 1 3 (41850923299360) box234_gram28 box234_gram37
private theorem box234_gram27_checked : box234_gram27.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram3_right = true :=
  Tree.checkToFrom_split_eq box234_gram27_run box234_gram27_left_eq box234_gram27_right_eq box234_gram28_checked box234_gram37_checked

def box234_gram3 : Tree 12 := .split 0 0x0 3 5 (-133260883664914) box234_gram4 box234_gram27
private theorem box234_gram3_checked : box234_gram3.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram2_left = true :=
  Tree.checkToFrom_split_eq box234_gram3_run box234_gram3_left_eq box234_gram3_right_eq box234_gram4_checked box234_gram27_checked

def box234_gram2 : Tree 12 := .split 0 0x0 1 3 (54603836475010) box234_gram3 box234_gram46
private theorem box234_gram2_checked : box234_gram2.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram1_left = true :=
  Tree.checkToFrom_split_eq box234_gram2_run box234_gram2_left_eq box234_gram2_right_eq box234_gram3_checked box234_gram46_checked

def box234_gram1 : Tree 12 := .split 3 0xb3a563a53250 1 3 (80109662826310) box234_gram2 box234_gram55
private theorem box234_gram1_checked : box234_gram1.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram0_left = true :=
  Tree.checkToFrom_split_eq box234_gram1_run box234_gram1_left_eq box234_gram1_right_eq box234_gram2_checked box234_gram55_checked

def box234_gram60 : Tree 12 := .split 5 0x9183b3a5819591839853 1 3 (50111740818977) box234_gram61 box234_gram64
private theorem box234_gram60_checked : box234_gram60.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram59_left = true :=
  Tree.checkToFrom_split_eq box234_gram60_run box234_gram60_left_eq box234_gram60_right_eq box234_gram61_checked box234_gram64_checked

def box234_gram59 : Tree 12 := .split 2 0x73106310 3 5 (-92474106692047) box234_gram60 box234_gram75
private theorem box234_gram59_checked : box234_gram59.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram58_left = true :=
  Tree.checkToFrom_split_eq box234_gram59_run box234_gram59_left_eq box234_gram59_right_eq box234_gram60_checked box234_gram75_checked

def box234_gram82 : Tree 12 := .split 2 0x63813281 3 5 (-92474106692047) box234_gram83 box234_gram94
private theorem box234_gram82_checked : box234_gram82.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram58_right = true :=
  Tree.checkToFrom_split_eq box234_gram82_run box234_gram82_left_eq box234_gram82_right_eq box234_gram83_checked box234_gram94_checked

def box234_gram58 : Tree 12 := .split 0 0x0 1 3 (71125471514245) box234_gram59 box234_gram82
private theorem box234_gram58_checked : box234_gram58.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram57_left = true :=
  Tree.checkToFrom_split_eq box234_gram58_run box234_gram58_left_eq box234_gram58_right_eq box234_gram59_checked box234_gram82_checked

def box234_gram57 : Tree 12 := .split 0 0x0 3 5 (-71348741169268) box234_gram58 box234_gram113
private theorem box234_gram57_checked : box234_gram57.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram56_left = true :=
  Tree.checkToFrom_split_eq box234_gram57_run box234_gram57_left_eq box234_gram57_right_eq box234_gram58_checked box234_gram113_checked

def box234_gram56 : Tree 12 := .split 0 0x0 1 3 (113152932904780) box234_gram57 box234_gram114
private theorem box234_gram56_checked : box234_gram56.checkToFrom (encodedSigns sides) (finish box234Bounds) box234_gram0_right = true :=
  Tree.checkToFrom_split_eq box234_gram56_run box234_gram56_left_eq box234_gram56_right_eq box234_gram57_checked box234_gram114_checked

def box234_gram0 : Tree 12 := .split 7 0x65a84097a1867394759031909170 3 5 (-113599472214826) box234_gram1 box234_gram56
private theorem box234_gram0_checked : box234_gram0.checkToFrom (encodedSigns sides) (finish box234Bounds) box234Start = true :=
  Tree.checkToFrom_split_eq box234_gram0_run box234_gram0_left_eq box234_gram0_right_eq box234_gram1_checked box234_gram56_checked

def box234 : CoherenceTree 12 := .box box234_gram0

theorem box234_checked : box234.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box234Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box234Start_eq box234_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
