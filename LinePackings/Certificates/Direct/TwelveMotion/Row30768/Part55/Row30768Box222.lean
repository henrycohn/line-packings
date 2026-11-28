module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram15
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram21
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram26
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram28
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram45
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram54
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram63
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram71
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram80
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram95
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box222.box222_gram96

/-! # Motion replay on coherence interval 222
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box222_gram10 : Tree 12 := .split 265 0xa6b8409743a6b186b0a594856394a574326471549683907380537082867273816381b871b371504187317631753184316431b031803197b0b890b5907590a730a6b8409743a6b186b0a5819594856394a574715496839183907380537082867273816381b871b3715041a83187317631753184316431b03197b0b890b5907590a730a6b8409743a6b186a1b5b0a5819594856394a574715496839183907380537082867273816381b871b3715041a83187317631753184316431b031803197b0b890b5907590a730a6b84097b186a1b5b0a581956394a5747154907380537082867273816381b871b3715041a8318731763175316431b03197b0b890b5907590a7304097b186a1b5b0a5715496839183907380537082867273816381b3715041873176317531b03197b0b890b59075904097b186b0a56394a57490738053867273816381b3715041763175316431b03197b0b8904097b186b0a594856394a574715490837082867273816381b3718731763197b0b5907590a73084316431b0318031b186819563947154b8939183908370828672968173816381b871b371807150418731763175314097b1868195948563947154b8939183908370828672968173816381b371b0718731763175318431643180317590b18681957154b893918390838053867273816381b3719451873176317531b8a5819571549153a05373816381435150418731753180314031a1307310 3 5 (-137961362634389) box222_gram11 box222_gram12
private theorem box222_gram10_checked : box222_gram10.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram9_left = true :=
  Tree.checkToFrom_split_eq box222_gram10_run box222_gram10_left_eq box222_gram10_right_eq box222_gram11_checked box222_gram12_checked

def box222_gram13 : Tree 12 := .split 40 0x639496437643867273816381b071b1868195948591839083764370828672b891738176318431643180318790b18681959183908371437082b89173816381b871b8a58195b0a391839153714343518731 3 5 (-137961362634389) box222_gram14 box222_gram15
private theorem box222_gram13_checked : box222_gram13.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram9_right = true :=
  Tree.checkToFrom_split_eq box222_gram13_run box222_gram13_left_eq box222_gram13_right_eq box222_gram14_checked box222_gram15_checked

def box222_gram9 : Tree 12 := .split 4 0x8053809591839853 1 3 (34721405879215) box222_gram10 box222_gram13
private theorem box222_gram9_checked : box222_gram9.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram5_right = true :=
  Tree.checkToFrom_split_eq box222_gram9_run box222_gram9_left_eq box222_gram9_right_eq box222_gram10_checked box222_gram13_checked

def box222_gram5 : Tree 12 := .split 4 0x5341504140317310 3 5 (-141959845169555) box222_gram6 box222_gram9
private theorem box222_gram5_checked : box222_gram5.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram4_left = true :=
  Tree.checkToFrom_split_eq box222_gram5_run box222_gram5_left_eq box222_gram5_right_eq box222_gram6_checked box222_gram9_checked

def box222_gram4 : Tree 12 := .split 2 0xa0534053 1 3 (41148701204579) box222_gram5 box222_gram16
private theorem box222_gram4_checked : box222_gram4.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram3_left = true :=
  Tree.checkToFrom_split_eq box222_gram4_run box222_gram4_left_eq box222_gram4_right_eq box222_gram5_checked box222_gram16_checked

def box222_gram20 : Tree 12 := .split 63 0x43a6b1868195a96491838672968173816381945176316431917043a68195715473816381918370828672873176317531643143a68195715491837381638175316431803181957154918386727381638187317631753181957154b89391837381638175908195918390838053504187317531403180954351504140317310 3 5 (-123933825165050) box222_gram21 box222_gram26
private theorem box222_gram20_checked : box222_gram20.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram19_left = true :=
  Tree.checkToFrom_split_eq box222_gram20_run box222_gram20_left_eq box222_gram20_right_eq box222_gram21_checked box222_gram26_checked

def box222_gram27 : Tree 12 := .split 6 0x504140318095435150414031 3 5 (-123933825165050) box222_gram28 box222_gram33
private theorem box222_gram27_checked : box222_gram27.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram19_right = true :=
  Tree.checkToFrom_split_eq box222_gram27_run box222_gram27_left_eq box222_gram27_right_eq box222_gram28_checked box222_gram33_checked

def box222_gram19 : Tree 12 := .split 1 0x9853 1 3 (41148701204579) box222_gram20 box222_gram27
private theorem box222_gram19_checked : box222_gram19.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram3_right = true :=
  Tree.checkToFrom_split_eq box222_gram19_run box222_gram19_left_eq box222_gram19_right_eq box222_gram20_checked box222_gram27_checked

def box222_gram3 : Tree 12 := .split 0 0x0 3 5 (-133962880099223) box222_gram4 box222_gram19
private theorem box222_gram3_checked : box222_gram3.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram2_left = true :=
  Tree.checkToFrom_split_eq box222_gram3_run box222_gram3_left_eq box222_gram3_right_eq box222_gram4_checked box222_gram19_checked

def box222_gram2 : Tree 12 := .split 0 0x0 1 3 (54003291855307) box222_gram3 box222_gram36
private theorem box222_gram2_checked : box222_gram2.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram1_left = true :=
  Tree.checkToFrom_split_eq box222_gram2_run box222_gram2_left_eq box222_gram2_right_eq box222_gram3_checked box222_gram36_checked

def box222_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79712473156762) box222_gram2 box222_gram45
private theorem box222_gram1_checked : box222_gram1.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram0_left = true :=
  Tree.checkToFrom_split_eq box222_gram1_run box222_gram1_left_eq box222_gram1_right_eq box222_gram2_checked box222_gram45_checked

def box222_gram50 : Tree 12 := .split 5 0x9183b3a5819591839853 1 3 (49494548956048) box222_gram51 box222_gram54
private theorem box222_gram50_checked : box222_gram50.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram49_left = true :=
  Tree.checkToFrom_split_eq box222_gram50_run box222_gram50_left_eq box222_gram50_right_eq box222_gram51_checked box222_gram54_checked

def box222_gram49 : Tree 12 := .split 2 0x73106310 3 5 (-92502105311620) box222_gram50 box222_gram63
private theorem box222_gram49_checked : box222_gram49.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram48_left = true :=
  Tree.checkToFrom_split_eq box222_gram49_run box222_gram49_left_eq box222_gram49_right_eq box222_gram50_checked box222_gram63_checked

def box222_gram70 : Tree 12 := .split 2 0x63813281 3 5 (-92502105311620) box222_gram71 box222_gram80
private theorem box222_gram70_checked : box222_gram70.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram48_right = true :=
  Tree.checkToFrom_split_eq box222_gram70_run box222_gram70_left_eq box222_gram70_right_eq box222_gram71_checked box222_gram80_checked

def box222_gram48 : Tree 12 := .split 0 0x0 1 3 (70694987358244) box222_gram49 box222_gram70
private theorem box222_gram48_checked : box222_gram48.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram47_left = true :=
  Tree.checkToFrom_split_eq box222_gram48_run box222_gram48_left_eq box222_gram48_right_eq box222_gram49_checked box222_gram70_checked

def box222_gram47 : Tree 12 := .split 0 0x0 3 5 (-71099440392364) box222_gram48 box222_gram95
private theorem box222_gram47_checked : box222_gram47.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram46_left = true :=
  Tree.checkToFrom_split_eq box222_gram47_run box222_gram47_left_eq box222_gram47_right_eq box222_gram48_checked box222_gram95_checked

def box222_gram46 : Tree 12 := .split 0 0x0 1 3 (113095864162637) box222_gram47 box222_gram96
private theorem box222_gram46_checked : box222_gram46.checkToFrom (encodedSigns sides) (finish box222Bounds) box222_gram0_right = true :=
  Tree.checkToFrom_split_eq box222_gram46_run box222_gram46_left_eq box222_gram46_right_eq box222_gram47_checked box222_gram96_checked

def box222_gram0 : Tree 12 := .split 8 0x65a8409784a6a1867394759031909170 3 5 (-113904770230876) box222_gram1 box222_gram46
private theorem box222_gram0_checked : box222_gram0.checkToFrom (encodedSigns sides) (finish box222Bounds) box222Start = true :=
  Tree.checkToFrom_split_eq box222_gram0_run box222_gram0_left_eq box222_gram0_right_eq box222_gram1_checked box222_gram46_checked

def box222 : CoherenceTree 12 := .box box222_gram0

theorem box222_checked : box222.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box222Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box222Start_eq box222_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
