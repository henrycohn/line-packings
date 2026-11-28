module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram218
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram235
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram244
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram252
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram259
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.box23860_30_gram282

/-! # Gram checks for row 23860 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_30_gram18 : Tree 12 := .split 9 0x703232407385425343514321215095305310 1 11 (77723882549631) box23860_30_gram19 box23860_30_gram22
private theorem box23860_30_gram18_checked : box23860_30_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram18_run box23860_30_gram18_left_eq box23860_30_gram18_right_eq box23860_30_gram19_checked box23860_30_gram22_checked

def box23860_30_gram8 : Tree 12 := .split 6 0x6052654061b5a5b442534051 0 5 (178877379691654) box23860_30_gram9 box23860_30_gram18
private theorem box23860_30_gram8_checked : box23860_30_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram8_run box23860_30_gram8_left_eq box23860_30_gram8_right_eq box23860_30_gram9_checked box23860_30_gram18_checked

def box23860_30_gram41 : Tree 12 := .split 3 0xa5b432505310 1 11 (88356662682082) box23860_30_gram42 box23860_30_gram49
private theorem box23860_30_gram41_checked : box23860_30_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram29_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram41_run box23860_30_gram41_left_eq box23860_30_gram41_right_eq box23860_30_gram42_checked box23860_30_gram49_checked

def box23860_30_gram29 : Tree 12 := .split 6 0x6052654164b061b061b5b051 0 5 (178877379691654) box23860_30_gram30 box23860_30_gram41
private theorem box23860_30_gram29_checked : box23860_30_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram29_run box23860_30_gram29_left_eq box23860_30_gram29_right_eq box23860_30_gram30_checked box23860_30_gram41_checked

def box23860_30_gram7 : Tree 12 := .split 1 0x8051 1 11 (83040272615857) box23860_30_gram8 box23860_30_gram29
private theorem box23860_30_gram7_checked : box23860_30_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram7_run box23860_30_gram7_left_eq box23860_30_gram7_right_eq box23860_30_gram8_checked box23860_30_gram29_checked

def box23860_30_gram58 : Tree 12 := .split 10 0x6543703263403240738542534351405195305310 1 11 (77723882549631) box23860_30_gram59 box23860_30_gram62
private theorem box23860_30_gram58_checked : box23860_30_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram57_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram58_run box23860_30_gram58_left_eq box23860_30_gram58_right_eq box23860_30_gram59_checked box23860_30_gram62_checked

def box23860_30_gram69 : Tree 12 := .split 9 0x654363427032324073854253435195305310 1 11 (77723882549631) box23860_30_gram70 box23860_30_gram73
private theorem box23860_30_gram69_checked : box23860_30_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram57_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram69_run box23860_30_gram69_left_eq box23860_30_gram69_right_eq box23860_30_gram70_checked box23860_30_gram73_checked

def box23860_30_gram57 : Tree 12 := .split 1 0xa5b4 0 5 (199301886361199) box23860_30_gram58 box23860_30_gram69
private theorem box23860_30_gram57_checked : box23860_30_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram56_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram57_run box23860_30_gram57_left_eq box23860_30_gram57_right_eq box23860_30_gram58_checked box23860_30_gram69_checked

def box23860_30_gram81 : Tree 12 := .split 2 0x95305310 1 11 (88356662682082) box23860_30_gram82 box23860_30_gram89
private theorem box23860_30_gram81_checked : box23860_30_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram80_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram81_run box23860_30_gram81_left_eq box23860_30_gram81_right_eq box23860_30_gram82_checked box23860_30_gram89_checked

def box23860_30_gram104 : Tree 12 := .split 9 0xa37270323240738542534351405154b1b051 0 5 (204408013028585) box23860_30_gram105 box23860_30_gram108
private theorem box23860_30_gram104_checked : box23860_30_gram104.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram96_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram104_run box23860_30_gram104_left_eq box23860_30_gram104_right_eq box23860_30_gram105_checked box23860_30_gram108_checked

def box23860_30_gram96 : Tree 12 := .split 2 0x95305310 1 11 (88356662682082) box23860_30_gram97 box23860_30_gram104
private theorem box23860_30_gram96_checked : box23860_30_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram80_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram96_run box23860_30_gram96_left_eq box23860_30_gram96_right_eq box23860_30_gram97_checked box23860_30_gram104_checked

def box23860_30_gram80 : Tree 12 := .split 1 0xa5b4 0 5 (199301886361199) box23860_30_gram81 box23860_30_gram96
private theorem box23860_30_gram80_checked : box23860_30_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram56_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram80_run box23860_30_gram80_left_eq box23860_30_gram80_right_eq box23860_30_gram81_checked box23860_30_gram96_checked

def box23860_30_gram56 : Tree 12 := .split 1 0x61b5 1 11 (83040272615857) box23860_30_gram57 box23860_30_gram80
private theorem box23860_30_gram56_checked : box23860_30_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram56_run box23860_30_gram56_left_eq box23860_30_gram56_right_eq box23860_30_gram57_checked box23860_30_gram80_checked

def box23860_30_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (189089633026427) box23860_30_gram7 box23860_30_gram56
private theorem box23860_30_gram6_checked : box23860_30_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram6_run box23860_30_gram6_left_eq box23860_30_gram6_right_eq box23860_30_gram7_checked box23860_30_gram56_checked

def box23860_30_gram121 : Tree 12 := .split 2 0xa5b45310 1 11 (98989442814533) box23860_30_gram122 box23860_30_gram129
private theorem box23860_30_gram121_checked : box23860_30_gram121.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram113_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram121_run box23860_30_gram121_left_eq box23860_30_gram121_right_eq box23860_30_gram122_checked box23860_30_gram129_checked

def box23860_30_gram113 : Tree 12 := .split 3 0x4310405154b1 0 5 (178877379691654) box23860_30_gram114 box23860_30_gram121
private theorem box23860_30_gram113_checked : box23860_30_gram113.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram112_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram113_run box23860_30_gram113_left_eq box23860_30_gram113_right_eq box23860_30_gram114_checked box23860_30_gram121_checked

def box23860_30_gram136 : Tree 12 := .split 4 0xa5b4ba6461b554b1 0 5 (178877379691654) box23860_30_gram137 box23860_30_gram140
private theorem box23860_30_gram136_checked : box23860_30_gram136.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram112_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram136_run box23860_30_gram136_left_eq box23860_30_gram136_right_eq box23860_30_gram137_checked box23860_30_gram140_checked

def box23860_30_gram112 : Tree 12 := .split 5 0x651061b061b5b0518051 1 11 (104305832880759) box23860_30_gram113 box23860_30_gram136
private theorem box23860_30_gram112_checked : box23860_30_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram111_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram112_run box23860_30_gram112_left_eq box23860_30_gram112_right_eq box23860_30_gram113_checked box23860_30_gram136_checked

def box23860_30_gram150 : Tree 12 := .split 19 0x94b0b960a37260424253a243a372703232407385425343514051954194b091b0b96054b1b051 0 5 (194195759693813) box23860_30_gram151 box23860_30_gram156
private theorem box23860_30_gram150_checked : box23860_30_gram150.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram149_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram150_run box23860_30_gram150_left_eq box23860_30_gram150_right_eq box23860_30_gram151_checked box23860_30_gram156_checked

def box23860_30_gram149 : Tree 12 := .split 4 0x6540614040515310 1 11 (98989442814533) box23860_30_gram150 box23860_30_gram161
private theorem box23860_30_gram149_checked : box23860_30_gram149.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram148_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram149_run box23860_30_gram149_left_eq box23860_30_gram149_right_eq box23860_30_gram150_checked box23860_30_gram161_checked

def box23860_30_gram175 : Tree 12 := .split 9 0x703291b0b960324042534351405154b1b051 0 5 (204408013028585) box23860_30_gram176 box23860_30_gram181
private theorem box23860_30_gram175_checked : box23860_30_gram175.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram174_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram175_run box23860_30_gram175_left_eq box23860_30_gram175_right_eq box23860_30_gram176_checked box23860_30_gram181_checked

def box23860_30_gram184 : Tree 12 := .split 9 0x703291b0b960324073854253435154b1b051 0 5 (204408013028585) box23860_30_gram185 box23860_30_gram192
private theorem box23860_30_gram184_checked : box23860_30_gram184.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram174_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram184_run box23860_30_gram184_left_eq box23860_30_gram184_right_eq box23860_30_gram185_checked box23860_30_gram192_checked

def box23860_30_gram174 : Tree 12 := .split 2 0x95305310 1 11 (98989442814533) box23860_30_gram175 box23860_30_gram184
private theorem box23860_30_gram174_checked : box23860_30_gram174.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram148_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram174_run box23860_30_gram174_left_eq box23860_30_gram174_right_eq box23860_30_gram175_checked box23860_30_gram184_checked

def box23860_30_gram148 : Tree 12 := .split 2 0xa5b454b1 0 5 (199301886361199) box23860_30_gram149 box23860_30_gram174
private theorem box23860_30_gram148_checked : box23860_30_gram148.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram147_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram148_run box23860_30_gram148_left_eq box23860_30_gram148_right_eq box23860_30_gram149_checked box23860_30_gram174_checked

def box23860_30_gram197 : Tree 12 := .split 13 0x703232408253425343514051954194b091b0b96061b554b1b051 0 5 (194195759693813) box23860_30_gram198 box23860_30_gram201
private theorem box23860_30_gram197_checked : box23860_30_gram197.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram196_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram197_run box23860_30_gram197_left_eq box23860_30_gram197_right_eq box23860_30_gram198_checked box23860_30_gram201_checked

def box23860_30_gram196 : Tree 12 := .split 3 0x738565405310 1 11 (109622222946984) box23860_30_gram197 box23860_30_gram204
private theorem box23860_30_gram196_checked : box23860_30_gram196.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram195_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram196_run box23860_30_gram196_left_eq box23860_30_gram196_right_eq box23860_30_gram197_checked box23860_30_gram204_checked

def box23860_30_gram210 : Tree 12 := .split 13 0xa37270323240425395434051954194b091b0b96061b554b1b051 0 5 (204408013028585) box23860_30_gram211 box23860_30_gram218
private theorem box23860_30_gram210_checked : box23860_30_gram210.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram209_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram210_run box23860_30_gram210_left_eq box23860_30_gram210_right_eq box23860_30_gram211_checked box23860_30_gram218_checked

def box23860_30_gram223 : Tree 12 := .split 18 0x4253a3727032324073854253843243514051954194b091b0b960324061b5425354b1b051 0 5 (204408013028585) box23860_30_gram224 box23860_30_gram227
private theorem box23860_30_gram223_checked : box23860_30_gram223.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram209_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram223_run box23860_30_gram223_left_eq box23860_30_gram223_right_eq box23860_30_gram224_checked box23860_30_gram227_checked

def box23860_30_gram209 : Tree 12 := .split 3 0x825343515310 1 11 (109622222946984) box23860_30_gram210 box23860_30_gram223
private theorem box23860_30_gram209_checked : box23860_30_gram209.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram195_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram209_run box23860_30_gram209_left_eq box23860_30_gram209_right_eq box23860_30_gram210_checked box23860_30_gram223_checked

def box23860_30_gram195 : Tree 12 := .split 2 0xa5b454b1 0 5 (199301886361199) box23860_30_gram196 box23860_30_gram209
private theorem box23860_30_gram195_checked : box23860_30_gram195.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram147_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram195_run box23860_30_gram195_left_eq box23860_30_gram195_right_eq box23860_30_gram196_checked box23860_30_gram209_checked

def box23860_30_gram147 : Tree 12 := .split 0 0x0 1 11 (104305832880759) box23860_30_gram148 box23860_30_gram195
private theorem box23860_30_gram147_checked : box23860_30_gram147.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram111_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram147_run box23860_30_gram147_left_eq box23860_30_gram147_right_eq box23860_30_gram148_checked box23860_30_gram195_checked

def box23860_30_gram111 : Tree 12 := .split 1 0x4381 0 5 (189089633026427) box23860_30_gram112 box23860_30_gram147
private theorem box23860_30_gram111_checked : box23860_30_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram111_run box23860_30_gram111_left_eq box23860_30_gram111_right_eq box23860_30_gram112_checked box23860_30_gram147_checked

def box23860_30_gram5 : Tree 12 := .split 0 0x0 1 11 (93673052748308) box23860_30_gram6 box23860_30_gram111
private theorem box23860_30_gram5_checked : box23860_30_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram5_run box23860_30_gram5_left_eq box23860_30_gram5_right_eq box23860_30_gram6_checked box23860_30_gram111_checked

def box23860_30_gram3 : Tree 12 := .split 0 0x0 0 5 (168665126356882) box23860_30_gram4 box23860_30_gram5
private theorem box23860_30_gram3_checked : box23860_30_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram3_run box23860_30_gram3_left_eq box23860_30_gram3_right_eq box23860_30_gram4_checked box23860_30_gram5_checked

def box23860_30_gram1 : Tree 12 := .split 17 0x50212130321021532130321021532130321021532130321021533210215321303210 1 11 (72407492483406) box23860_30_gram2 box23860_30_gram3
private theorem box23860_30_gram1_checked : box23860_30_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram1_run box23860_30_gram1_left_eq box23860_30_gram1_right_eq box23860_30_gram2_checked box23860_30_gram3_checked

def box23860_30_gram251 : Tree 12 := .split 3 0x845343515310 1 11 (120255003079435) box23860_30_gram252 box23860_30_gram259
private theorem box23860_30_gram251_checked : box23860_30_gram251.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram243_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram251_run box23860_30_gram251_left_eq box23860_30_gram251_right_eq box23860_30_gram252_checked box23860_30_gram259_checked

def box23860_30_gram243 : Tree 12 := .split 2 0xa5b454b1 0 5 (199301886361199) box23860_30_gram244 box23860_30_gram251
private theorem box23860_30_gram243_checked : box23860_30_gram243.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram242_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram243_run box23860_30_gram243_left_eq box23860_30_gram243_right_eq box23860_30_gram244_checked box23860_30_gram251_checked

def box23860_30_gram262 : Tree 12 := .split 4 0x61b061b554b1b051 0 5 (199301886361199) box23860_30_gram263 box23860_30_gram266
private theorem box23860_30_gram262_checked : box23860_30_gram262.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram242_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram262_run box23860_30_gram262_left_eq box23860_30_gram262_right_eq box23860_30_gram263_checked box23860_30_gram266_checked

def box23860_30_gram242 : Tree 12 := .split 2 0x73855310 1 11 (125571393145661) box23860_30_gram243 box23860_30_gram262
private theorem box23860_30_gram242_checked : box23860_30_gram242.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram234_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram242_run box23860_30_gram242_left_eq box23860_30_gram242_right_eq box23860_30_gram243_checked box23860_30_gram262_checked

def box23860_30_gram234 : Tree 12 := .split 3 0x61b5654054b1 0 5 (189089633026427) box23860_30_gram235 box23860_30_gram242
private theorem box23860_30_gram234_checked : box23860_30_gram234.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram233_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram234_run box23860_30_gram234_left_eq box23860_30_gram234_right_eq box23860_30_gram235_checked box23860_30_gram242_checked

def box23860_30_gram233 : Tree 12 := .split 0 0x0 1 11 (136204173278112) box23860_30_gram234 box23860_30_gram273
private theorem box23860_30_gram233_checked : box23860_30_gram233.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram231_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram233_run box23860_30_gram233_left_eq box23860_30_gram233_right_eq box23860_30_gram234_checked box23860_30_gram273_checked

def box23860_30_gram231 : Tree 12 := .split 0 0x0 0 5 (168665126356882) box23860_30_gram232 box23860_30_gram233
private theorem box23860_30_gram231_checked : box23860_30_gram231.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram230_left = true :=
  Tree.checkToFrom_split_eq box23860_30_gram231_run box23860_30_gram231_left_eq box23860_30_gram231_right_eq box23860_30_gram232_checked box23860_30_gram233_checked

def box23860_30_gram230 : Tree 12 := .split 16 0x5021213032102153213032102153213032102153213032102153213032102153 1 11 (157469733543014) box23860_30_gram231 box23860_30_gram282
private theorem box23860_30_gram230_checked : box23860_30_gram230.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram230_run box23860_30_gram230_left_eq box23860_30_gram230_right_eq box23860_30_gram231_checked box23860_30_gram282_checked

def box23860_30_gram0 : Tree 12 := .split 2 0xb1857185 1 11 (114938613013210) box23860_30_gram1 box23860_30_gram230
private theorem box23860_30_gram0_checked : box23860_30_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_start = true :=
  Tree.checkToFrom_split_eq box23860_30_gram0_run box23860_30_gram0_left_eq box23860_30_gram0_right_eq box23860_30_gram1_checked box23860_30_gram230_checked

def box23860_30 : CoherenceTree 12 := .box box23860_30_gram0

theorem box23860_30_checked : box23860_30.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (209329421742506, 209514139695972) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209514139695972)) (t := box23860_30_gram0)
    box23860_30_start_eq box23860_30_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
