module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram18
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram21
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram24
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram29
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram38
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram43
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram46
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram55
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram61
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram65
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram70
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram75
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram83
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram94
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram109
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box228.box228_gram110

/-! # Motion replay on coherence interval 228
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box228_gram12 : Tree 12 := .split 181 0x4097b186b0a56394a57471549083805370828672968173816381b371504187317631753184316431b031803197b0b890b5907590a7304097b186b0a5819594856394a57471549183908380537082867296817381638150417631753184316431b03197b0b5907590a7304097b186b0a5819594856394a574715491839083805370828672968173816381504187317631753184316431b031803197b0b5907590a7304097b186b0a5819594856394a5743264715491839083805370828672968173816381b871504187317631753184316431b031803197b0b5907590a7304097b186819594856394715491839083805370828672968173816381504187317631753184316431b03180314097b1868195948571549183805386726381504176317531843197b075909083708286727381638187317631b03180314097b18681957154b89391839083805386727381b371b071873176317531b8a57154a053638143515041753140317310 3 5 (-137564267488803) box228_gram13 box228_gram16
private theorem box228_gram12_checked : box228_gram12.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram11_left = true :=
  Tree.checkToFrom_split_eq box228_gram12_run box228_gram12_left_eq box228_gram12_right_eq box228_gram13_checked box228_gram16_checked

def box228_gram17 : Tree 12 := .split 142 0xb1867154764370828672b89173816381b0717631643197b087907590b1867154764370828672b89173816381b071763197b087907590b186639471549643764370828672b89173816381b871b071763197b087907590b1867154764370828672b89173816381b0717631643197b087907590b186639471549643764370828672b89173816381b0717631643197b087907590b186639471549643764370828672b8917381819594859183908376437381638184316431803197b087907590b1868195639491839083964370828672b891b871b07176316431803197b08790b8a5b0a581959485918390837143708273816381b071a54184318031b590a186b0a58195918387315031b5908195b0a391839083a1537143435150414031 3 5 (-137564267488803) box228_gram18 box228_gram21
private theorem box228_gram17_checked : box228_gram17.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram11_right = true :=
  Tree.checkToFrom_split_eq box228_gram17_run box228_gram17_left_eq box228_gram17_right_eq box228_gram18_checked box228_gram21_checked

def box228_gram11 : Tree 12 := .split 4 0x8053809550419853 1 3 (35097820228742) box228_gram12 box228_gram17
private theorem box228_gram11_checked : box228_gram11.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram5_right = true :=
  Tree.checkToFrom_split_eq box228_gram11_run box228_gram11_left_eq box228_gram11_right_eq box228_gram12_checked box228_gram17_checked

def box228_gram5 : Tree 12 := .split 4 0x4351534140317310 3 5 (-141516153298811) box228_gram6 box228_gram11
private theorem box228_gram5_checked : box228_gram5.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram4_left = true :=
  Tree.checkToFrom_split_eq box228_gram5_run box228_gram5_left_eq box228_gram5_right_eq box228_gram6_checked box228_gram11_checked

def box228_gram4 : Tree 12 := .split 2 0xb3a5a053 1 3 (41499710340158) box228_gram5 box228_gram24
private theorem box228_gram4_checked : box228_gram4.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram3_left = true :=
  Tree.checkToFrom_split_eq box228_gram4_run box228_gram4_left_eq box228_gram4_right_eq box228_gram5_checked box228_gram24_checked

def box228_gram28 : Tree 12 := .split 121 0x43a6b1868195a964715496839183867273816381b87194518731763175316431917043a6b186819571549183867273816381b871873176317531643143a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b18681957154918386727381638187317631753164318195715491838672738163817631753143a68195715491838672738163817631753181957154918386727381638187317631753164318195715491837381638181959183759081957154b89391839083805350418731753140318095b3714351504140317310 3 5 (-123682484305378) box228_gram29 box228_gram36
private theorem box228_gram28_checked : box228_gram28.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram27_left = true :=
  Tree.checkToFrom_split_eq box228_gram28_run box228_gram28_left_eq box228_gram28_right_eq box228_gram29_checked box228_gram36_checked

def box228_gram37 : Tree 12 := .split 4 0x8095504140314351 3 5 (-123682484305378) box228_gram38 box228_gram43
private theorem box228_gram37_checked : box228_gram37.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram27_right = true :=
  Tree.checkToFrom_split_eq box228_gram37_run box228_gram37_left_eq box228_gram37_right_eq box228_gram38_checked box228_gram43_checked

def box228_gram27 : Tree 12 := .split 2 0x9853a053 1 3 (41499710340158) box228_gram28 box228_gram37
private theorem box228_gram27_checked : box228_gram27.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram3_right = true :=
  Tree.checkToFrom_split_eq box228_gram27_run box228_gram27_left_eq box228_gram27_right_eq box228_gram28_checked box228_gram37_checked

def box228_gram3 : Tree 12 := .split 0 0x0 3 5 (-133612381678794) box228_gram4 box228_gram27
private theorem box228_gram3_checked : box228_gram3.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram2_left = true :=
  Tree.checkToFrom_split_eq box228_gram3_run box228_gram3_left_eq box228_gram3_right_eq box228_gram4_checked box228_gram27_checked

def box228_gram2 : Tree 12 := .split 0 0x0 1 3 (54303490562990) box228_gram3 box228_gram46
private theorem box228_gram2_checked : box228_gram2.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram1_left = true :=
  Tree.checkToFrom_split_eq box228_gram2_run box228_gram2_left_eq box228_gram2_right_eq box228_gram3_checked box228_gram46_checked

def box228_gram1 : Tree 12 := .split 3 0xb3a563a53250 1 3 (79911051008654) box228_gram2 box228_gram55
private theorem box228_gram1_checked : box228_gram1.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram0_left = true :=
  Tree.checkToFrom_split_eq box228_gram1_run box228_gram1_left_eq box228_gram1_right_eq box228_gram2_checked box228_gram55_checked

def box228_gram64 : Tree 12 := .split 1 0x8095 3 5 (-103120504830133) box228_gram65 box228_gram70
private theorem box228_gram64_checked : box228_gram64.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram60_right = true :=
  Tree.checkToFrom_split_eq box228_gram64_run box228_gram64_left_eq box228_gram64_right_eq box228_gram65_checked box228_gram70_checked

def box228_gram60 : Tree 12 := .split 5 0x9183b3a5819591839853 1 3 (49803150392855) box228_gram61 box228_gram64
private theorem box228_gram60_checked : box228_gram60.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram59_left = true :=
  Tree.checkToFrom_split_eq box228_gram60_run box228_gram60_left_eq box228_gram60_right_eq box228_gram61_checked box228_gram64_checked

def box228_gram59 : Tree 12 := .split 2 0x73106310 3 5 (-92488422728303) box228_gram60 box228_gram75
private theorem box228_gram59_checked : box228_gram59.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram58_left = true :=
  Tree.checkToFrom_split_eq box228_gram59_run box228_gram59_left_eq box228_gram59_right_eq box228_gram60_checked box228_gram75_checked

def box228_gram82 : Tree 12 := .split 2 0x63813281 3 5 (-92488422728303) box228_gram83 box228_gram94
private theorem box228_gram82_checked : box228_gram82.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram58_right = true :=
  Tree.checkToFrom_split_eq box228_gram82_run box228_gram82_left_eq box228_gram82_right_eq box228_gram83_checked box228_gram94_checked

def box228_gram58 : Tree 12 := .split 0 0x0 1 3 (70910370668385) box228_gram59 box228_gram82
private theorem box228_gram58_checked : box228_gram58.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram57_left = true :=
  Tree.checkToFrom_split_eq box228_gram58_run box228_gram58_left_eq box228_gram58_right_eq box228_gram59_checked box228_gram82_checked

def box228_gram57 : Tree 12 := .split 0 0x0 3 5 (-71224258524644) box228_gram58 box228_gram109
private theorem box228_gram57_checked : box228_gram57.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram56_left = true :=
  Tree.checkToFrom_split_eq box228_gram57_run box228_gram57_left_eq box228_gram57_right_eq box228_gram58_checked box228_gram109_checked

def box228_gram56 : Tree 12 := .split 0 0x0 1 3 (113124811219445) box228_gram57 box228_gram110
private theorem box228_gram56_checked : box228_gram56.checkToFrom (encodedSigns sides) (finish box228Bounds) box228_gram0_right = true :=
  Tree.checkToFrom_split_eq box228_gram56_run box228_gram56_left_eq box228_gram56_right_eq box228_gram57_checked box228_gram110_checked

def box228_gram0 : Tree 12 := .split 8 0x65a8409784a6a1867394759031909170 3 5 (-113752586931962) box228_gram1 box228_gram56
private theorem box228_gram0_checked : box228_gram0.checkToFrom (encodedSigns sides) (finish box228Bounds) box228Start = true :=
  Tree.checkToFrom_split_eq box228_gram0_run box228_gram0_left_eq box228_gram0_right_eq box228_gram1_checked box228_gram56_checked

def box228 : CoherenceTree 12 := .box box228_gram0

theorem box228_checked : box228.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box228Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box228Start_eq box228_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
