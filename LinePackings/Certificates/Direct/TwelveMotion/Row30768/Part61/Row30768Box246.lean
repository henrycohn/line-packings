module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram18
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram22
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram29
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram32
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram34
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram40
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram41
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram49
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram52
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram53
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram56
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram63
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram69
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram75
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram82
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram87
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram95
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram108
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram127
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.box246_gram128

/-! # Motion replay on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box246_gram12 : Tree 12 := .split 1 0x7310 3 5 (-136366949602711) box246_gram13 box246_gram18
private theorem box246_gram12_checked : box246_gram12.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram11_left = true :=
  Tree.checkToFrom_split_eq box246_gram12_run box246_gram12_left_eq box246_gram12_right_eq box246_gram13_checked box246_gram18_checked

def box246_gram28 : Tree 12 := .split 0 0x0 3 5 (-134460914796428) box246_gram29 box246_gram32
private theorem box246_gram28_checked : box246_gram28.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram27_left = true :=
  Tree.checkToFrom_split_eq box246_gram28_run box246_gram28_left_eq box246_gram28_right_eq box246_gram29_checked box246_gram32_checked

def box246_gram27 : Tree 12 := .split 164 0x7394b07197b0b1867154918370828672b89173816381b0717631803187907590b18681959485739471549183908370828672b89173816381b87176318431803197b087907590b18681959485739471549183908370828672b89173816381b871b07184517631803197b087907590b1868195948573947154918370828672b89173816381b871b0718451763197b087907590b18681959485739471549183908370828672b89173816381b871b07184517631803197b087907590b186739471548672b89173816381b071763197b087907590b18681958095948571549183908370828672b89173816381b071845176318431803197b087907590b186819571549183908370828672b89173816381b8717631803197b087907590b8a5b0a58195809591839083708273816381608180318790b590b0a58195809591839083985381538053b0715031 1 3 (39391207539042) box246_gram28 box246_gram33
private theorem box246_gram27_checked : box246_gram27.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram21_right = true :=
  Tree.checkToFrom_split_eq box246_gram27_run box246_gram27_left_eq box246_gram27_right_eq box246_gram28_checked box246_gram33_checked

def box246_gram21 : Tree 12 := .split 1 0x4351 3 5 (-136366949602711) box246_gram22 box246_gram27
private theorem box246_gram21_checked : box246_gram21.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram11_right = true :=
  Tree.checkToFrom_split_eq box246_gram21_run box246_gram21_left_eq box246_gram21_right_eq box246_gram22_checked box246_gram27_checked

def box246_gram11 : Tree 12 := .split 1 0x5041 1 3 (36228455514436) box246_gram12 box246_gram21
private theorem box246_gram11_checked : box246_gram11.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram5_right = true :=
  Tree.checkToFrom_split_eq box246_gram11_run box246_gram11_left_eq box246_gram11_right_eq box246_gram12_checked box246_gram21_checked

def box246_gram5 : Tree 12 := .split 1 0x4031 3 5 (-140179019215277) box246_gram6 box246_gram11
private theorem box246_gram5_checked : box246_gram5.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram4_left = true :=
  Tree.checkToFrom_split_eq box246_gram5_run box246_gram5_left_eq box246_gram5_right_eq box246_gram6_checked box246_gram11_checked

def box246_gram4 : Tree 12 := .split 3 0xb3a5a0534053 1 3 (42553959563648) box246_gram5 box246_gram34
private theorem box246_gram4_checked : box246_gram4.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram3_left = true :=
  Tree.checkToFrom_split_eq box246_gram4_run box246_gram4_left_eq box246_gram4_right_eq box246_gram5_checked box246_gram34_checked

def box246_gram39 : Tree 12 := .split 180 0x4097b18680957154b893928390837082867273816381b371504187317631753197b0759032504097809532647154908380537082867273816381b07150417631753197b075904097b186819580957154b8939183908380537082867273816381b371b071504187317631753197b075904097b186819580957154b8939183908380537082867273816381b371b071504176317531643197b075904097b1867154b893908380537082867273816381b371b07150417631753197b075904097b186819580957154b8939183908380537082867273816381b371b07150418731763197b075904097b18681957154b893918390838053867273816381b371b07150417631753197b075904097b186819591837082867273816381b0718731763197b0b186819580957154b893918390838053867273816381b371b0715041873176317531b18681957154b8939183708273816381b0317590b3a581958095918390839853a153a0538053 1 3 (36228455514436) box246_gram40 box246_gram41
private theorem box246_gram39_checked : box246_gram39.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram38_left = true :=
  Tree.checkToFrom_split_eq box246_gram39_run box246_gram39_left_eq box246_gram39_right_eq box246_gram40_checked box246_gram41_checked

def box246_gram38 : Tree 12 := .split 37 0x91837082867273816381b37176318031819571549183867273816381873176317531b186819591837381638181957154b89391834031759090838053b371435150418731753140317310 3 5 (-122922656530178) box246_gram39 box246_gram46
private theorem box246_gram38_checked : box246_gram38.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram37_left = true :=
  Tree.checkToFrom_split_eq box246_gram38_run box246_gram38_left_eq box246_gram38_right_eq box246_gram39_checked box246_gram46_checked

def box246_gram48 : Tree 12 := .split 79 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b381b0717631803197b087907590b18681957154b0a3918390837082b891b381638180318790759081958095918390837082b891b07180318790b1868195809591839083b8915031b186819580959183908350414031b3a581958095b89391839853a05390534351 1 3 (48879463612860) box246_gram49 box246_gram52
private theorem box246_gram48_checked : box246_gram48.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram47_left = true :=
  Tree.checkToFrom_split_eq box246_gram48_run box246_gram48_left_eq box246_gram48_right_eq box246_gram49_checked box246_gram52_checked

def box246_gram47 : Tree 12 := .split 0 0x0 3 5 (-122922656530178) box246_gram48 box246_gram53
private theorem box246_gram47_checked : box246_gram47.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram37_right = true :=
  Tree.checkToFrom_split_eq box246_gram47_run box246_gram47_left_eq box246_gram47_right_eq box246_gram48_checked box246_gram53_checked

def box246_gram37 : Tree 12 := .split 3 0x80959853a053 1 3 (42553959563648) box246_gram38 box246_gram47
private theorem box246_gram37_checked : box246_gram37.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram3_right = true :=
  Tree.checkToFrom_split_eq box246_gram37_run box246_gram37_left_eq box246_gram37_right_eq box246_gram38_checked box246_gram47_checked

def box246_gram3 : Tree 12 := .split 3 0x504140317310 3 5 (-132554879990145) box246_gram4 box246_gram37
private theorem box246_gram3_checked : box246_gram3.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram2_left = true :=
  Tree.checkToFrom_split_eq box246_gram3_run box246_gram3_left_eq box246_gram3_right_eq box246_gram4_checked box246_gram37_checked

def box246_gram2 : Tree 12 := .split 0 0x0 1 3 (55204967662073) box246_gram3 box246_gram56
private theorem box246_gram2_checked : box246_gram2.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram1_left = true :=
  Tree.checkToFrom_split_eq box246_gram2_run box246_gram2_left_eq box246_gram2_right_eq box246_gram3_checked box246_gram56_checked

def box246_gram1 : Tree 12 := .split 3 0xb3a563a53250 1 3 (80506983858923) box246_gram2 box246_gram63
private theorem box246_gram1_checked : box246_gram1.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram0_left = true :=
  Tree.checkToFrom_split_eq box246_gram1_run box246_gram1_left_eq box246_gram1_right_eq box246_gram2_checked box246_gram63_checked

def box246_gram74 : Tree 12 := .split 4 0x8095918350414031 3 5 (-102866997869588) box246_gram75 box246_gram82
private theorem box246_gram74_checked : box246_gram74.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram68_right = true :=
  Tree.checkToFrom_split_eq box246_gram74_run box246_gram74_left_eq box246_gram74_right_eq box246_gram75_checked box246_gram82_checked

def box246_gram68 : Tree 12 := .split 2 0xb3a59853 1 3 (50728880513712) box246_gram69 box246_gram74
private theorem box246_gram68_checked : box246_gram68.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram67_left = true :=
  Tree.checkToFrom_split_eq box246_gram68_run box246_gram68_left_eq box246_gram68_right_eq box246_gram69_checked box246_gram74_checked

def box246_gram67 : Tree 12 := .split 2 0x73106310 3 5 (-92443562668965) box246_gram68 box246_gram87
private theorem box246_gram67_checked : box246_gram67.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram66_left = true :=
  Tree.checkToFrom_split_eq box246_gram67_run box246_gram67_left_eq box246_gram67_right_eq box246_gram68_checked box246_gram87_checked

def box246_gram94 : Tree 12 := .split 1 0x3281 3 5 (-92443562668965) box246_gram95 box246_gram108
private theorem box246_gram94_checked : box246_gram94.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram66_right = true :=
  Tree.checkToFrom_split_eq box246_gram94_run box246_gram94_left_eq box246_gram94_right_eq box246_gram95_checked box246_gram108_checked

def box246_gram66 : Tree 12 := .split 0 0x0 1 3 (71554809562201) box246_gram67 box246_gram94
private theorem box246_gram66_checked : box246_gram66.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram65_left = true :=
  Tree.checkToFrom_split_eq box246_gram66_run box246_gram66_left_eq box246_gram66_right_eq box246_gram67_checked box246_gram94_checked

def box246_gram65 : Tree 12 := .split 0 0x0 3 5 (-71596692267718) box246_gram66 box246_gram127
private theorem box246_gram65_checked : box246_gram65.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram64_left = true :=
  Tree.checkToFrom_split_eq box246_gram65_run box246_gram65_left_eq box246_gram65_right_eq box246_gram66_checked box246_gram127_checked

def box246_gram64 : Tree 12 := .split 0 0x0 1 3 (113206667659178) box246_gram65 box246_gram128
private theorem box246_gram64_checked : box246_gram64.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram0_right = true :=
  Tree.checkToFrom_split_eq box246_gram64_run box246_gram64_left_eq box246_gram64_right_eq box246_gram65_checked box246_gram128_checked

def box246_gram0 : Tree 12 := .split 7 0x65a8409784a6a186739431909170 3 5 (-113290433070211) box246_gram1 box246_gram64
private theorem box246_gram0_checked : box246_gram0.checkToFrom (encodedSigns sides) (finish box246Bounds) box246Start = true :=
  Tree.checkToFrom_split_eq box246_gram0_run box246_gram0_left_eq box246_gram0_right_eq box246_gram1_checked box246_gram64_checked

def box246 : CoherenceTree 12 := .box box246_gram0

theorem box246_checked : box246.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box246Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box246Start_eq box246_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
