module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram11
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram12
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram15
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram21
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram26
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram28
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram33
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram45
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram51
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram54
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram63
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram71
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram80
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram95
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.box221_gram96

/-! # Motion replay on coherence interval 221
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box221_gram10 : Tree 12 := .split 239 0xa6b8409743a6b186b0a594856394a574715496839073a86380537082867273816381b871b371504187317631753184316431b031803197b0b890b5907590a730a6b84097b186b0a5819594856394a574715496839183907380537082867273816381b871b371504187317631753184316431b03197b0b890b5907590a7304097b186b0a5819594856394a574715496839183907380537082867273816381b3715041a83187317631753184316431b031803197b0b890b5907590a7304097b186a1b5b0a5819594856394a57432647154968391839083907380537082867273816381b371504187317631753184316431b031803197b0b890b5907590a7304097b186b0a5819594856394a574715496839183908380537082867273816381504187317631753184316431b031803197b0b5907590a7304097b1868195948563949183908380537082867273816381b87150418731763184316431b031803197b04097b186819594856394715496839183908380537082867273816381b871504187317631753184316431b031803197b0b1868195948571549183b8937082867273816381b371b0718731763175318431b031803175904097b18681957154b89391839083a053805373816381b371435150418731753180314031a1307310 3 5 (-138027447647429) box221_gram11 box221_gram12
private theorem box221_gram10_checked : box221_gram10.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram9_left = true :=
  Tree.checkToFrom_split_eq box221_gram10_run box221_gram10_left_eq box221_gram10_right_eq box221_gram11_checked box221_gram12_checked

def box221_gram13 : Tree 12 := .split 28 0xb186819594857154918376437082b8917381b871b07184316431879075909083708263818031879081959183b8a58195b0a3918390834351 3 5 (-138027447647429) box221_gram14 box221_gram15
private theorem box221_gram13_checked : box221_gram13.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram9_right = true :=
  Tree.checkToFrom_split_eq box221_gram13_run box221_gram13_left_eq box221_gram13_right_eq box221_gram14_checked box221_gram15_checked

def box221_gram9 : Tree 12 := .split 3 0x805380959853 1 3 (34658692732583) box221_gram10 box221_gram13
private theorem box221_gram9_checked : box221_gram9.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram5_right = true :=
  Tree.checkToFrom_split_eq box221_gram9_run box221_gram9_left_eq box221_gram9_right_eq box221_gram10_checked box221_gram13_checked

def box221_gram5 : Tree 12 := .split 3 0x534150414031 3 5 (-142033695821333) box221_gram6 box221_gram9
private theorem box221_gram5_checked : box221_gram5.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram4_left = true :=
  Tree.checkToFrom_split_eq box221_gram5_run box221_gram5_left_eq box221_gram5_right_eq box221_gram6_checked box221_gram9_checked

def box221_gram4 : Tree 12 := .split 3 0xb3a5a0534053 1 3 (41090219517723) box221_gram5 box221_gram16
private theorem box221_gram4_checked : box221_gram4.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram3_left = true :=
  Tree.checkToFrom_split_eq box221_gram4_run box221_gram4_left_eq box221_gram4_right_eq box221_gram5_checked box221_gram16_checked

def box221_gram20 : Tree 12 := .split 50 0x43a68195a96491838672968173816381945176316431917043a68195715491837082867273816381763175316431803181959183867273816381873176318195918373816381819571549183753175908195918390838053403180954351504140317310 3 5 (-123975621650188) box221_gram21 box221_gram26
private theorem box221_gram20_checked : box221_gram20.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram19_left = true :=
  Tree.checkToFrom_split_eq box221_gram20_run box221_gram20_left_eq box221_gram20_right_eq box221_gram21_checked box221_gram26_checked

def box221_gram27 : Tree 12 := .split 6 0x504140318095435150414031 3 5 (-123975621650188) box221_gram28 box221_gram33
private theorem box221_gram27_checked : box221_gram27.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram19_right = true :=
  Tree.checkToFrom_split_eq box221_gram27_run box221_gram27_left_eq box221_gram27_right_eq box221_gram28_checked box221_gram33_checked

def box221_gram19 : Tree 12 := .split 1 0x9853 1 3 (41090219517723) box221_gram20 box221_gram27
private theorem box221_gram19_checked : box221_gram19.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram3_right = true :=
  Tree.checkToFrom_split_eq box221_gram19_run box221_gram19_left_eq box221_gram19_right_eq box221_gram20_checked box221_gram27_checked

def box221_gram3 : Tree 12 := .split 0 0x0 3 5 (-134021199473524) box221_gram4 box221_gram19
private theorem box221_gram3_checked : box221_gram3.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram2_left = true :=
  Tree.checkToFrom_split_eq box221_gram3_run box221_gram3_left_eq box221_gram3_right_eq box221_gram4_checked box221_gram19_checked

def box221_gram2 : Tree 12 := .split 0 0x0 1 3 (53953273088003) box221_gram3 box221_gram36
private theorem box221_gram2_checked : box221_gram2.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram1_left = true :=
  Tree.checkToFrom_split_eq box221_gram2_run box221_gram2_left_eq box221_gram2_right_eq box221_gram3_checked box221_gram36_checked

def box221_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79679380228563) box221_gram2 box221_gram45
private theorem box221_gram1_checked : box221_gram1.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram0_left = true :=
  Tree.checkToFrom_split_eq box221_gram1_run box221_gram1_left_eq box221_gram1_right_eq box221_gram2_checked box221_gram45_checked

def box221_gram50 : Tree 12 := .split 6 0xb8939183b3a5819591839853 1 3 (49443114452916) box221_gram51 box221_gram54
private theorem box221_gram50_checked : box221_gram50.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram49_left = true :=
  Tree.checkToFrom_split_eq box221_gram50_run box221_gram50_left_eq box221_gram50_right_eq box221_gram51_checked box221_gram54_checked

def box221_gram49 : Tree 12 := .split 2 0x73106310 3 5 (-92504324357000) box221_gram50 box221_gram63
private theorem box221_gram49_checked : box221_gram49.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram48_left = true :=
  Tree.checkToFrom_split_eq box221_gram49_run box221_gram49_left_eq box221_gram49_right_eq box221_gram50_checked box221_gram63_checked

def box221_gram70 : Tree 12 := .split 2 0x63813281 3 5 (-92504324357000) box221_gram71 box221_gram80
private theorem box221_gram70_checked : box221_gram70.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram48_right = true :=
  Tree.checkToFrom_split_eq box221_gram70_run box221_gram70_left_eq box221_gram70_right_eq box221_gram71_checked box221_gram80_checked

def box221_gram48 : Tree 12 := .split 0 0x0 1 3 (70659062958389) box221_gram49 box221_gram70
private theorem box221_gram48_checked : box221_gram48.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram47_left = true :=
  Tree.checkToFrom_split_eq box221_gram48_run box221_gram48_left_eq box221_gram48_right_eq box221_gram49_checked box221_gram70_checked

def box221_gram47 : Tree 12 := .split 0 0x0 3 5 (-71078604887148) box221_gram48 box221_gram95
private theorem box221_gram47_checked : box221_gram47.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram46_left = true :=
  Tree.checkToFrom_split_eq box221_gram47_run box221_gram47_left_eq box221_gram47_right_eq box221_gram48_checked box221_gram95_checked

def box221_gram46 : Tree 12 := .split 0 0x0 1 3 (113090959969335) box221_gram47 box221_gram96
private theorem box221_gram46_checked : box221_gram46.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram0_right = true :=
  Tree.checkToFrom_split_eq box221_gram46_run box221_gram46_left_eq box221_gram46_right_eq box221_gram47_checked box221_gram96_checked

def box221_gram0 : Tree 12 := .split 8 0x65a8409784a6a1867394759031909170 3 5 (-113930043826851) box221_gram1 box221_gram46
private theorem box221_gram0_checked : box221_gram0.checkToFrom (encodedSigns sides) (finish box221Bounds) box221Start = true :=
  Tree.checkToFrom_split_eq box221_gram0_run box221_gram0_left_eq box221_gram0_right_eq box221_gram1_checked box221_gram46_checked

def box221 : CoherenceTree 12 := .box box221_gram0

theorem box221_checked : box221.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box221Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box221Start_eq box221_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
