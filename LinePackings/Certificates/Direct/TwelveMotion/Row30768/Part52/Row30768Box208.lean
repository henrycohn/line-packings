module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram13
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram21
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram26
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram43
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram48
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram57
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram63
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram70
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram83
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.box208_gram84

/-! # Motion replay on coherence interval 208
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box208_gram9 : Tree 12 := .split 71 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b18681958095a9857154b8939853915375439143 1 3 (33844009249053) box208_gram10 box208_gram13
private theorem box208_gram9_checked : box208_gram9.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram5_right = true :=
  Tree.checkToFrom_split_eq box208_gram9_run box208_gram9_left_eq box208_gram9_right_eq box208_gram10_checked box208_gram13_checked

def box208_gram5 : Tree 12 := .split 5 0x43515341504140317310 3 5 (-142991210071345) box208_gram6 box208_gram9
private theorem box208_gram5_checked : box208_gram5.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram4_left = true :=
  Tree.checkToFrom_split_eq box208_gram5_run box208_gram5_left_eq box208_gram5_right_eq box208_gram6_checked box208_gram9_checked

def box208_gram4 : Tree 12 := .split 3 0xb3a5a153a053 1 3 (40330474092135) box208_gram5 box208_gram16
private theorem box208_gram4_checked : box208_gram4.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram3_left = true :=
  Tree.checkToFrom_split_eq box208_gram4_run box208_gram4_left_eq box208_gram4_right_eq box208_gram5_checked box208_gram16_checked

def box208_gram20 : Tree 12 := .split 92 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b89391839083805373815041403180956381b371435150418731753140317310 3 5 (-124516549143695) box208_gram21 box208_gram26
private theorem box208_gram20_checked : box208_gram20.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram19_left = true :=
  Tree.checkToFrom_split_eq box208_gram20_run box208_gram20_left_eq box208_gram20_right_eq box208_gram21_checked box208_gram26_checked

def box208_gram19 : Tree 12 := .split 1 0x9853 1 3 (40330474092135) box208_gram20 box208_gram27
private theorem box208_gram19_checked : box208_gram19.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram3_right = true :=
  Tree.checkToFrom_split_eq box208_gram19_run box208_gram19_left_eq box208_gram19_right_eq box208_gram20_checked box208_gram27_checked

def box208_gram3 : Tree 12 := .split 0 0x0 3 5 (-134776834643451) box208_gram4 box208_gram19
private theorem box208_gram3_checked : box208_gram3.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram2_left = true :=
  Tree.checkToFrom_split_eq box208_gram3_run box208_gram3_left_eq box208_gram3_right_eq box208_gram4_checked box208_gram19_checked

def box208_gram2 : Tree 12 := .split 0 0x0 1 3 (53303403778298) box208_gram3 box208_gram36
private theorem box208_gram2_checked : box208_gram2.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram1_left = true :=
  Tree.checkToFrom_split_eq box208_gram2_run box208_gram2_left_eq box208_gram2_right_eq box208_gram3_checked box208_gram36_checked

def box208_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79249263150625) box208_gram2 box208_gram43
private theorem box208_gram1_checked : box208_gram1.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram0_left = true :=
  Tree.checkToFrom_split_eq box208_gram1_run box208_gram1_left_eq box208_gram1_right_eq box208_gram2_checked box208_gram43_checked

def box208_gram47 : Tree 12 := .split 2 0x73106310 3 5 (-92531583834447) box208_gram48 box208_gram57
private theorem box208_gram47_checked : box208_gram47.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram46_left = true :=
  Tree.checkToFrom_split_eq box208_gram47_run box208_gram47_left_eq box208_gram47_right_eq box208_gram48_checked box208_gram57_checked

def box208_gram62 : Tree 12 := .split 2 0x63813281 3 5 (-92531583834447) box208_gram63 box208_gram70
private theorem box208_gram62_checked : box208_gram62.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram46_right = true :=
  Tree.checkToFrom_split_eq box208_gram62_run box208_gram62_left_eq box208_gram62_right_eq box208_gram63_checked box208_gram70_checked

def box208_gram46 : Tree 12 := .split 0 0x0 1 3 (70191350053543) box208_gram47 box208_gram62
private theorem box208_gram46_checked : box208_gram46.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram45_left = true :=
  Tree.checkToFrom_split_eq box208_gram46_run box208_gram46_left_eq box208_gram46_right_eq box208_gram47_checked box208_gram62_checked

def box208_gram45 : Tree 12 := .split 0 0x0 3 5 (-70806904024955) box208_gram46 box208_gram83
private theorem box208_gram45_checked : box208_gram45.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram44_left = true :=
  Tree.checkToFrom_split_eq box208_gram45_run box208_gram45_left_eq box208_gram45_right_eq box208_gram46_checked box208_gram83_checked

def box208_gram44 : Tree 12 := .split 0 0x0 1 3 (113025155701115) box208_gram45 box208_gram84
private theorem box208_gram44_checked : box208_gram44.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram0_right = true :=
  Tree.checkToFrom_split_eq box208_gram44_run box208_gram44_left_eq box208_gram44_right_eq box208_gram45_checked box208_gram84_checked

def box208_gram0 : Tree 12 := .split 9 0x65a8409784a6a18673943281759031909170 3 5 (-114256263643938) box208_gram1 box208_gram44
private theorem box208_gram0_checked : box208_gram0.checkToFrom (encodedSigns sides) (finish box208Bounds) box208Start = true :=
  Tree.checkToFrom_split_eq box208_gram0_run box208_gram0_left_eq box208_gram0_right_eq box208_gram1_checked box208_gram44_checked

def box208 : CoherenceTree 12 := .box box208_gram0

theorem box208_checked : box208.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box208Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box208Start_eq box208_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
