module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram18
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram24
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram37
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram38
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram44
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram49
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram50
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram53
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram56
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram57
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram60
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram67
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram73
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram79
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram86
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram91
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram99
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram112
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram131
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.box248_gram132

/-! # Motion replay on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box248_gram12 : Tree 12 := .split 1 0x7310 3 5 (-136233354295201) box248_gram13 box248_gram18
private theorem box248_gram12_checked : box248_gram12.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram11_left = true :=
  Tree.checkToFrom_split_eq box248_gram12_run box248_gram12_left_eq box248_gram12_right_eq box248_gram13_checked box248_gram18_checked

def box248_gram32 : Tree 12 := .split 76 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183908370828672b89173816381b871b07176318431803197b0b5907590b18681959183908370828672b89173816381b871b07143518731763180315031a7307310 3 5 (-134335088077407) box248_gram33 box248_gram36
private theorem box248_gram32_checked : box248_gram32.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram31_left = true :=
  Tree.checkToFrom_split_eq box248_gram32_run box248_gram32_left_eq box248_gram32_right_eq box248_gram33_checked box248_gram36_checked

def box248_gram31 : Tree 12 := .split 139 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681958095715470828672b8917381b871763197b087907590918390837082738163816081b07180318790b0a581958095918390839853815380535031 1 3 (39512710862590) box248_gram32 box248_gram37
private theorem box248_gram31_checked : box248_gram31.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram23_right = true :=
  Tree.checkToFrom_split_eq box248_gram31_run box248_gram31_left_eq box248_gram31_right_eq box248_gram32_checked box248_gram37_checked

def box248_gram23 : Tree 12 := .split 1 0x4351 3 5 (-136233354295201) box248_gram24 box248_gram31
private theorem box248_gram23_checked : box248_gram23.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram11_right = true :=
  Tree.checkToFrom_split_eq box248_gram23_run box248_gram23_left_eq box248_gram23_right_eq box248_gram24_checked box248_gram31_checked

def box248_gram11 : Tree 12 := .split 1 0x5041 1 3 (36354210454671) box248_gram12 box248_gram23
private theorem box248_gram11_checked : box248_gram11.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram5_right = true :=
  Tree.checkToFrom_split_eq box248_gram11_run box248_gram11_left_eq box248_gram11_right_eq box248_gram12_checked box248_gram23_checked

def box248_gram5 : Tree 12 := .split 1 0x4031 3 5 (-140029886730790) box248_gram6 box248_gram11
private theorem box248_gram5_checked : box248_gram5.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram4_left = true :=
  Tree.checkToFrom_split_eq box248_gram5_run box248_gram5_left_eq box248_gram5_right_eq box248_gram6_checked box248_gram11_checked

def box248_gram4 : Tree 12 := .split 2 0xa0534053 1 3 (42671211270509) box248_gram5 box248_gram38
private theorem box248_gram4_checked : box248_gram4.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram3_left = true :=
  Tree.checkToFrom_split_eq box248_gram4_run box248_gram4_left_eq box248_gram4_right_eq box248_gram5_checked box248_gram38_checked

def box248_gram45 : Tree 12 := .split 69 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b8917381873176317531b1867154b89173816381753171548672738194518731763175318431b0317590715491839083708273816381608143518731753180317590 3 5 (-127637256551974) box248_gram46 box248_gram49
private theorem box248_gram45_checked : box248_gram45.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram43_right = true :=
  Tree.checkToFrom_split_eq box248_gram45_run box248_gram45_left_eq box248_gram45_right_eq box248_gram46_checked box248_gram49_checked

def box248_gram43 : Tree 12 := .split 18 0xb1868195b893918381959183908380538195918381959183b3a5819591839853a153a053 1 3 (36354210454671) box248_gram44 box248_gram45
private theorem box248_gram43_checked : box248_gram43.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram42_left = true :=
  Tree.checkToFrom_split_eq box248_gram43_run box248_gram43_left_eq box248_gram43_right_eq box248_gram44_checked box248_gram45_checked

def box248_gram42 : Tree 12 := .split 34 0x43a6708273816381b37181957154918386728731763175316431803191708195918370827381638181957154918375908195918390838053504187317531403173104310 3 5 (-122837691244335) box248_gram43 box248_gram50
private theorem box248_gram42_checked : box248_gram42.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram41_left = true :=
  Tree.checkToFrom_split_eq box248_gram42_run box248_gram42_left_eq box248_gram42_right_eq box248_gram43_checked box248_gram50_checked

def box248_gram52 : Tree 12 := .split 111 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b891803187907590b18681958095918390837082b8916381803187908195809573945031948591839083504184314031b3a581958095b1a3b89391839853a153a05390534351 1 3 (48988212086347) box248_gram53 box248_gram56
private theorem box248_gram52_checked : box248_gram52.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram51_left = true :=
  Tree.checkToFrom_split_eq box248_gram52_run box248_gram52_left_eq box248_gram52_right_eq box248_gram53_checked box248_gram56_checked

def box248_gram51 : Tree 12 := .split 0 0x0 3 5 (-122837691244335) box248_gram52 box248_gram57
private theorem box248_gram51_checked : box248_gram51.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram41_right = true :=
  Tree.checkToFrom_split_eq box248_gram51_run box248_gram51_left_eq box248_gram51_right_eq box248_gram52_checked box248_gram57_checked

def box248_gram41 : Tree 12 := .split 3 0x80959853a053 1 3 (42671211270509) box248_gram42 box248_gram51
private theorem box248_gram41_checked : box248_gram41.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram3_right = true :=
  Tree.checkToFrom_split_eq box248_gram41_run box248_gram41_left_eq box248_gram41_right_eq box248_gram42_checked box248_gram51_checked

def box248_gram3 : Tree 12 := .split 3 0x504140317310 3 5 (-132436821859612) box248_gram4 box248_gram41
private theorem box248_gram3_checked : box248_gram3.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram2_left = true :=
  Tree.checkToFrom_split_eq box248_gram3_run box248_gram3_left_eq box248_gram3_right_eq box248_gram4_checked box248_gram41_checked

def box248_gram2 : Tree 12 := .split 0 0x0 1 3 (55305212902185) box248_gram3 box248_gram60
private theorem box248_gram2_checked : box248_gram2.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram1_left = true :=
  Tree.checkToFrom_split_eq box248_gram2_run box248_gram2_left_eq box248_gram2_right_eq box248_gram3_checked box248_gram60_checked

def box248_gram1 : Tree 12 := .split 3 0xb3a563a53250 1 3 (80573216165537) box248_gram2 box248_gram67
private theorem box248_gram1_checked : box248_gram1.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram0_left = true :=
  Tree.checkToFrom_split_eq box248_gram1_run box248_gram1_left_eq box248_gram1_right_eq box248_gram2_checked box248_gram67_checked

def box248_gram78 : Tree 12 := .split 4 0x8095918350414031 3 5 (-102838391755280) box248_gram79 box248_gram86
private theorem box248_gram78_checked : box248_gram78.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram72_right = true :=
  Tree.checkToFrom_split_eq box248_gram78_run box248_gram78_left_eq box248_gram78_right_eq box248_gram79_checked box248_gram86_checked

def box248_gram72 : Tree 12 := .split 2 0xb3a59853 1 3 (50831730900283) box248_gram73 box248_gram78
private theorem box248_gram72_checked : box248_gram72.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram71_left = true :=
  Tree.checkToFrom_split_eq box248_gram72_run box248_gram72_left_eq box248_gram72_right_eq box248_gram73_checked box248_gram78_checked

def box248_gram71 : Tree 12 := .split 2 0x73106310 3 5 (-92438222881502) box248_gram72 box248_gram91
private theorem box248_gram71_checked : box248_gram71.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram70_left = true :=
  Tree.checkToFrom_split_eq box248_gram71_run box248_gram71_left_eq box248_gram71_right_eq box248_gram72_checked box248_gram91_checked

def box248_gram98 : Tree 12 := .split 1 0x3281 3 5 (-92438222881502) box248_gram99 box248_gram112
private theorem box248_gram98_checked : box248_gram98.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram70_right = true :=
  Tree.checkToFrom_split_eq box248_gram98_run box248_gram98_left_eq box248_gram98_right_eq box248_gram99_checked box248_gram112_checked

def box248_gram70 : Tree 12 := .split 0 0x0 1 3 (71626252161732) box248_gram71 box248_gram98
private theorem box248_gram70_checked : box248_gram70.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram69_left = true :=
  Tree.checkToFrom_split_eq box248_gram70_run box248_gram70_left_eq box248_gram70_right_eq box248_gram71_checked box248_gram98_checked

def box248_gram69 : Tree 12 := .split 0 0x0 3 5 (-71637885133946) box248_gram70 box248_gram131
private theorem box248_gram69_checked : box248_gram69.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram68_left = true :=
  Tree.checkToFrom_split_eq box248_gram69_run box248_gram69_left_eq box248_gram69_right_eq box248_gram70_checked box248_gram131_checked

def box248_gram68 : Tree 12 := .split 0 0x0 1 3 (113215294684631) box248_gram69 box248_gram132
private theorem box248_gram68_checked : box248_gram68.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram0_right = true :=
  Tree.checkToFrom_split_eq box248_gram68_run box248_gram68_left_eq box248_gram68_right_eq box248_gram69_checked box248_gram132_checked

def box248_gram0 : Tree 12 := .split 7 0x65a8409784a6a186739431909170 3 5 (-113238560629058) box248_gram1 box248_gram68
private theorem box248_gram0_checked : box248_gram0.checkToFrom (encodedSigns sides) (finish box248Bounds) box248Start = true :=
  Tree.checkToFrom_split_eq box248_gram0_run box248_gram0_left_eq box248_gram0_right_eq box248_gram1_checked box248_gram68_checked

def box248 : CoherenceTree 12 := .box box248_gram0

theorem box248_checked : box248.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box248Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box248Start_eq box248_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
