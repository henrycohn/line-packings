module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram15
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram28
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram45
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram54
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram63
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram71
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram80
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram95
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.box220_gram96

/-! # Motion replay on coherence interval 220
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box220_gram10 : Tree 12 := .split 326 0xa6b84297409743a6b186b0a594856394a57471549073a86380537082867273816381b871b371504187317631753184316431b031803197b0b890b5907590a730a6b8409743a6b186b0a5819594856394a57471549683928391839073a86380537082867273816381b871b371504187317631753184316431b03197b0b890b5907590a730a6b8409743a6b186b0a5819594856394a57492643264715496839183907380537082867273816381b871b371504187317631753184316431b03197b0b890b5907590a730a6b8409743a6b186b0a581956394a574715496839183907380537082867273816381b871b3715041a8318731763175316431b03197b0b890b5907590a730a6b84097b186a1b5b0a5819591839083907380537082867273816381b871b3715041a83187317631b03197b0b890b5904097b186a1b5b0a594856394a5747154907380537082867273816381b371504187317631753184316431b031803197b0b890b5907590a73042974097b186b0a5819594856394a5747154968392839183908390737082867273816381b371504187317631753184316431b031803197b0b890b59075903250a7304097b186b0a5819594856394a574326471549183908370828672968173816381b3718071504187317631753184316431b031803197b0b5907590a7304097b1868195948563947154b8939183908370828672968173816381b871b3718071504187317631753184316431b031803197b04097b1868195948563947154b893918370828672968173816381b371b0717631753184316431b03180317590b1868195948563947154b8939183908380538672968173816381b371945150418731763175318431643180317590b8a5819591537143638143514031a1307310 3 5 (-138093504821479) box220_gram11 box220_gram12
private theorem box220_gram10_checked : box220_gram10.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram9_left = true :=
  Tree.checkToFrom_split_eq box220_gram10_run box220_gram10_left_eq box220_gram10_right_eq box220_gram11_checked box220_gram12_checked

def box220_gram13 : Tree 12 := .split 38 0x764373816381b07184316431b18681959485639491838672b891b8717643714396817381843164318790b8a581959485b0a391836381a54184318031a18681959183a1539153435150414031 3 5 (-138093504821479) box220_gram14 box220_gram15
private theorem box220_gram13_checked : box220_gram13.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram9_right = true :=
  Tree.checkToFrom_split_eq box220_gram13_run box220_gram13_left_eq box220_gram13_right_eq box220_gram14_checked box220_gram15_checked

def box220_gram9 : Tree 12 := .split 3 0x918398539053 1 3 (34595986038603) box220_gram10 box220_gram13
private theorem box220_gram9_checked : box220_gram9.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram5_right = true :=
  Tree.checkToFrom_split_eq box220_gram9_run box220_gram9_left_eq box220_gram9_right_eq box220_gram10_checked box220_gram13_checked

def box220_gram5 : Tree 12 := .split 3 0x534150414031 3 5 (-142107518490932) box220_gram6 box220_gram9
private theorem box220_gram5_checked : box220_gram5.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram4_left = true :=
  Tree.checkToFrom_split_eq box220_gram5_run box220_gram5_left_eq box220_gram5_right_eq box220_gram6_checked box220_gram9_checked

def box220_gram4 : Tree 12 := .split 2 0xb3a5a053 1 3 (41031743501643) box220_gram5 box220_gram16
private theorem box220_gram4_checked : box220_gram4.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram3_left = true :=
  Tree.checkToFrom_split_eq box220_gram4_run box220_gram4_left_eq box220_gram4_right_eq box220_gram5_checked box220_gram16_checked

def box220_gram27 : Tree 12 := .split 4 0x8095504140314351 3 5 (-124017391412571) box220_gram28 box220_gram33
private theorem box220_gram27_checked : box220_gram27.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram19_right = true :=
  Tree.checkToFrom_split_eq box220_gram27_run box220_gram27_left_eq box220_gram27_right_eq box220_gram28_checked box220_gram33_checked

def box220_gram19 : Tree 12 := .split 1 0x9853 1 3 (41031743501643) box220_gram20 box220_gram27
private theorem box220_gram19_checked : box220_gram19.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram3_right = true :=
  Tree.checkToFrom_split_eq box220_gram19_run box220_gram19_left_eq box220_gram19_right_eq box220_gram20_checked box220_gram27_checked

def box220_gram3 : Tree 12 := .split 0 0x0 3 5 (-134079491152025) box220_gram4 box220_gram19
private theorem box220_gram3_checked : box220_gram3.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram2_left = true :=
  Tree.checkToFrom_split_eq box220_gram3_run box220_gram3_left_eq box220_gram3_right_eq box220_gram4_checked box220_gram19_checked

def box220_gram2 : Tree 12 := .split 0 0x0 1 3 (53903258427723) box220_gram3 box220_gram36
private theorem box220_gram2_checked : box220_gram2.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram1_left = true :=
  Tree.checkToFrom_split_eq box220_gram2_run box220_gram2_left_eq box220_gram2_right_eq box220_gram3_checked box220_gram36_checked

def box220_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79646288279883) box220_gram2 box220_gram45
private theorem box220_gram1_checked : box220_gram1.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram0_left = true :=
  Tree.checkToFrom_split_eq box220_gram1_run box220_gram1_left_eq box220_gram1_right_eq box220_gram2_checked box220_gram45_checked

def box220_gram50 : Tree 12 := .split 5 0x9183b3a5819591839853 1 3 (49391679708381) box220_gram51 box220_gram54
private theorem box220_gram50_checked : box220_gram50.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram49_left = true :=
  Tree.checkToFrom_split_eq box220_gram50_run box220_gram50_left_eq box220_gram50_right_eq box220_gram51_checked box220_gram54_checked

def box220_gram49 : Tree 12 := .split 2 0x73106310 3 5 (-92506525898729) box220_gram50 box220_gram63
private theorem box220_gram49_checked : box220_gram49.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram48_left = true :=
  Tree.checkToFrom_split_eq box220_gram49_run box220_gram49_left_eq box220_gram49_right_eq box220_gram50_checked box220_gram63_checked

def box220_gram70 : Tree 12 := .split 2 0x63813281 3 5 (-92506525898729) box220_gram71 box220_gram80
private theorem box220_gram70_checked : box220_gram70.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram48_right = true :=
  Tree.checkToFrom_split_eq box220_gram70_run box220_gram70_left_eq box220_gram70_right_eq box220_gram71_checked box220_gram80_checked

def box220_gram48 : Tree 12 := .split 0 0x0 1 3 (70623130841199) box220_gram49 box220_gram70
private theorem box220_gram48_checked : box220_gram48.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram47_left = true :=
  Tree.checkToFrom_split_eq box220_gram48_run box220_gram48_left_eq box220_gram48_right_eq box220_gram49_checked box220_gram70_checked

def box220_gram47 : Tree 12 := .split 0 0x0 3 5 (-71057760124341) box220_gram48 box220_gram95
private theorem box220_gram47_checked : box220_gram47.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram46_left = true :=
  Tree.checkToFrom_split_eq box220_gram47_run box220_gram47_left_eq box220_gram47_right_eq box220_gram48_checked box220_gram95_checked

def box220_gram46 : Tree 12 := .split 0 0x0 1 3 (113086033106834) box220_gram47 box220_gram96
private theorem box220_gram46_checked : box220_gram46.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram0_right = true :=
  Tree.checkToFrom_split_eq box220_gram46_run box220_gram46_left_eq box220_gram46_right_eq box220_gram47_checked box220_gram96_checked

def box220_gram0 : Tree 12 := .split 7 0x65a8409784a6a186739431909170 3 5 (-113955291673117) box220_gram1 box220_gram46
private theorem box220_gram0_checked : box220_gram0.checkToFrom (encodedSigns sides) (finish box220Bounds) box220Start = true :=
  Tree.checkToFrom_split_eq box220_gram0_run box220_gram0_left_eq box220_gram0_right_eq box220_gram1_checked box220_gram46_checked

def box220 : CoherenceTree 12 := .box box220_gram0

theorem box220_checked : box220.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box220Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box220Start_eq box220_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
