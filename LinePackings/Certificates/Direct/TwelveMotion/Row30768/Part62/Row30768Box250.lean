module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram8
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram19
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram22
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram24
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram30
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram37
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram38
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram44
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram48
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram52
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram58
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram61
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram64
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram65
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram68
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram72
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram79
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram90
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram100
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram115
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram134
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram143
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.box250_gram144

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box250_gram7 : Tree 12 := .split 1 0xb071 1 3 (35362267387786) box250_gram8 box250_gram11
private theorem box250_gram7_checked : box250_gram7.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram6_left = true :=
  Tree.checkToFrom_split_eq box250_gram7_run box250_gram7_left_eq box250_gram7_right_eq box250_gram8_checked box250_gram11_checked

def box250_gram6 : Tree 12 := .split 1 0xa053 1 3 (40553038025031) box250_gram7 box250_gram14
private theorem box250_gram6_checked : box250_gram6.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram5_left = true :=
  Tree.checkToFrom_split_eq box250_gram6_run box250_gram6_left_eq box250_gram6_right_eq box250_gram7_checked box250_gram14_checked

def box250_gram18 : Tree 12 := .split 130 0x63b94297409743a6b186b0a581959485a5743264715492832183805370828672968173816381b871b371504187317631753184316431b03197b0b59075909170a730321063b9a6b8409743a6b186b0a59485a57432647154b893a89321839083805370828672968173816381b871b371504187317631753184316431b0318031b5907590a950a73063b9a6b8409743a6b18681959485a57432647154b893a89391839083805370828672968173816381b871b37150418731763175318431b03180317590a950a7304097b18681959485a5747154b89391839083a053867273816381b371873176317531843180317590a730819571549183908370826381873175317310 3 5 (-136455514355184) box250_gram19 box250_gram22
private theorem box250_gram18_checked : box250_gram18.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram17_left = true :=
  Tree.checkToFrom_split_eq box250_gram18_run box250_gram18_left_eq box250_gram18_right_eq box250_gram19_checked box250_gram22_checked

def box250_gram29 : Tree 12 := .split 1 0x9853 1 3 (37957652706408) box250_gram30 box250_gram33
private theorem box250_gram29_checked : box250_gram29.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram23_right = true :=
  Tree.checkToFrom_split_eq box250_gram29_run box250_gram29_left_eq box250_gram29_right_eq box250_gram30_checked box250_gram33_checked

def box250_gram23 : Tree 12 := .split 6 0x608180318195918381959183 3 5 (-136455514355184) box250_gram24 box250_gram29
private theorem box250_gram23_checked : box250_gram23.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram17_right = true :=
  Tree.checkToFrom_split_eq box250_gram23_run box250_gram23_left_eq box250_gram23_right_eq box250_gram24_checked box250_gram29_checked

def box250_gram17 : Tree 12 := .split 4 0x8053809598535041 1 3 (35362267387786) box250_gram18 box250_gram23
private theorem box250_gram17_checked : box250_gram17.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram16_left = true :=
  Tree.checkToFrom_split_eq box250_gram17_run box250_gram17_left_eq box250_gram17_right_eq box250_gram18_checked box250_gram23_checked

def box250_gram36 : Tree 12 := .split 123 0x4097b18681958095715421549083a95370828672b891638150417631753197b07590917042974097b186819580959485a5749283908370828672b89173816381b07184515041763197b091703250a7304097b186819580959485326471549183908370828672b89173816381b07184515041873176317531643197b04097b1868195809594857154918370828672b89173816381b0718451504187317631753197b091704097b18681959485715491837082867273816381b071763175318431b0317590a950b1868195b893918390838053867273816381b371504187317631403181958095a9857154918398536381435150417531 1 3 (35362267387786) box250_gram37 box250_gram38
private theorem box250_gram36_checked : box250_gram36.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram16_right = true :=
  Tree.checkToFrom_split_eq box250_gram36_run box250_gram36_left_eq box250_gram36_right_eq box250_gram37_checked box250_gram38_checked

def box250_gram16 : Tree 12 := .split 2 0x40317310 3 5 (-133740530536371) box250_gram17 box250_gram36
private theorem box250_gram16_checked : box250_gram16.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram15_left = true :=
  Tree.checkToFrom_split_eq box250_gram16_run box250_gram16_left_eq box250_gram16_right_eq box250_gram17_checked box250_gram36_checked

def box250_gram47 : Tree 12 := .split 96 0xb186819594857154918370828672b8916381b071845176318790759073507310b186819571549183908370828672b89163817631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907350b186b8a58195715491839083708286726381b0717631803197b0879075907350819571549183b0a390837082b3817381803197b08790759081958095918390837082b89163816081b07184318031879081958095b0a391839853915391435031 1 3 (45743808662275) box250_gram48 box250_gram51
private theorem box250_gram47_checked : box250_gram47.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram43_right = true :=
  Tree.checkToFrom_split_eq box250_gram47_run box250_gram47_left_eq box250_gram47_right_eq box250_gram48_checked box250_gram51_checked

def box250_gram43 : Tree 12 := .split 5 0x50414031b1a8a1534351 3 5 (-133740530536371) box250_gram44 box250_gram47
private theorem box250_gram43_checked : box250_gram43.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram15_right = true :=
  Tree.checkToFrom_split_eq box250_gram43_run box250_gram43_left_eq box250_gram43_right_eq box250_gram44_checked box250_gram47_checked

def box250_gram15 : Tree 12 := .split 1 0xb893 1 3 (40553038025031) box250_gram16 box250_gram43
private theorem box250_gram15_checked : box250_gram15.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram5_right = true :=
  Tree.checkToFrom_split_eq box250_gram15_run box250_gram15_left_eq box250_gram15_right_eq box250_gram16_checked box250_gram43_checked

def box250_gram5 : Tree 12 := .split 0 0x0 3 5 (-139170498173996) box250_gram6 box250_gram15
private theorem box250_gram5_checked : box250_gram5.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram4_left = true :=
  Tree.checkToFrom_split_eq box250_gram5_run box250_gram5_left_eq box250_gram5_right_eq box250_gram6_checked box250_gram15_checked

def box250_gram4 : Tree 12 := .split 3 0xb3a5a0534053 1 3 (50934579299520) box250_gram5 box250_gram52
private theorem box250_gram4_checked : box250_gram4.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram3_left = true :=
  Tree.checkToFrom_split_eq box250_gram4_run box250_gram4_left_eq box250_gram4_right_eq box250_gram5_checked box250_gram52_checked

def box250_gram60 : Tree 12 := .split 177 0xa6b8b186a9647154a89392838672b891968173816381b071763197b087907590b186b8a5715470828672b89173816381b0717631803197b087907590b18681959485a964a5647154918390838672b89173816381b071763165318431803197b087907590b1868195948571548672b8919681658173816381b07176318431643197b087907590b186715470828672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18671549183908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b186819571549183908370828672b89173816381b071763197b087907590b186715470828672b89173816381b0717631803197b087907590b186819580957154b0a3918390837082803197b0b89087907590b3a581958095b0a3b893918390839853a153a05343515031 1 3 (45743808662275) box250_gram61 box250_gram64
private theorem box250_gram60_checked : box250_gram60.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram59_left = true :=
  Tree.checkToFrom_split_eq box250_gram60_run box250_gram60_left_eq box250_gram60_right_eq box250_gram61_checked box250_gram64_checked

def box250_gram59 : Tree 12 := .split 3 0x7082b0718031 3 5 (-121231622536286) box250_gram60 box250_gram65
private theorem box250_gram59_checked : box250_gram59.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram57_right = true :=
  Tree.checkToFrom_split_eq box250_gram59_run box250_gram59_left_eq box250_gram59_right_eq box250_gram60_checked box250_gram65_checked

def box250_gram57 : Tree 12 := .split 21 0x9183819571549183708273816381873175318195715491837531819591837590b3a590839853a0538053 1 3 (40553038025031) box250_gram58 box250_gram59
private theorem box250_gram57_checked : box250_gram57.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram56_left = true :=
  Tree.checkToFrom_split_eq box250_gram57_run box250_gram57_left_eq box250_gram57_right_eq box250_gram58_checked box250_gram59_checked

def box250_gram56 : Tree 12 := .split 4 0x8095504140317310 3 5 (-114152682173826) box250_gram57 box250_gram68
private theorem box250_gram56_checked : box250_gram56.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram55_left = true :=
  Tree.checkToFrom_split_eq box250_gram56_run box250_gram56_left_eq box250_gram56_right_eq box250_gram57_checked box250_gram68_checked

def box250_gram71 : Tree 12 := .split 2 0x50414031 3 5 (-114152682173826) box250_gram72 box250_gram79
private theorem box250_gram71_checked : box250_gram71.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram55_right = true :=
  Tree.checkToFrom_split_eq box250_gram71_run box250_gram71_left_eq box250_gram71_right_eq box250_gram72_checked box250_gram79_checked

def box250_gram55 : Tree 12 := .split 1 0x9853 1 3 (50934579299520) box250_gram56 box250_gram71
private theorem box250_gram55_checked : box250_gram55.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram3_right = true :=
  Tree.checkToFrom_split_eq box250_gram55_run box250_gram55_left_eq box250_gram55_right_eq box250_gram56_checked box250_gram71_checked

def box250_gram3 : Tree 12 := .split 0 0x0 3 5 (-128310562898746) box250_gram4 box250_gram55
private theorem box250_gram3_checked : box250_gram3.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram2_left = true :=
  Tree.checkToFrom_split_eq box250_gram3_run box250_gram3_left_eq box250_gram3_right_eq box250_gram4_checked box250_gram55_checked

def box250_gram2 : Tree 12 := .split 3 0xb3a563a53250 1 3 (71697661848499) box250_gram3 box250_gram90
private theorem box250_gram2_checked : box250_gram2.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram1_left = true :=
  Tree.checkToFrom_split_eq box250_gram2_run box250_gram2_left_eq box250_gram2_right_eq box250_gram3_checked box250_gram90_checked

def box250_gram114 : Tree 12 := .split 1 0x9853 1 3 (92460744397478) box250_gram115 box250_gram134
private theorem box250_gram114_checked : box250_gram114.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram113_left = true :=
  Tree.checkToFrom_split_eq box250_gram114_run box250_gram114_left_eq box250_gram114_right_eq box250_gram115_checked box250_gram134_checked

def box250_gram113 : Tree 12 := .split 4 0x6021213063813281 3 5 (-65083149099724) box250_gram114 box250_gram143
private theorem box250_gram113_checked : box250_gram113.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram99_right = true :=
  Tree.checkToFrom_split_eq box250_gram113_run box250_gram113_left_eq box250_gram113_right_eq box250_gram114_checked box250_gram143_checked

def box250_gram99 : Tree 12 := .split 0 0x0 1 3 (71697661848499) box250_gram100 box250_gram113
private theorem box250_gram99_checked : box250_gram99.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram1_right = true :=
  Tree.checkToFrom_split_eq box250_gram99_run box250_gram99_left_eq box250_gram99_right_eq box250_gram100_checked box250_gram113_checked

def box250_gram1 : Tree 12 := .split 0 0x0 3 5 (-99994801448905) box250_gram2 box250_gram99
private theorem box250_gram1_checked : box250_gram1.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram0_left = true :=
  Tree.checkToFrom_split_eq box250_gram1_run box250_gram1_left_eq box250_gram1_right_eq box250_gram2_checked box250_gram99_checked

def box250_gram0 : Tree 12 := .split 8 0x65a8409784a6a1867394759031909170 1 3 (113223826946457) box250_gram1 box250_gram144
private theorem box250_gram0_checked : box250_gram0.checkToFrom (encodedSigns sides) (finish box250Bounds) box250Start = true :=
  Tree.checkToFrom_split_eq box250_gram0_run box250_gram0_left_eq box250_gram0_right_eq box250_gram1_checked box250_gram144_checked

def box250 : CoherenceTree 12 := .box box250_gram0

theorem box250_checked : box250.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box250Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box250Start_eq box250_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
