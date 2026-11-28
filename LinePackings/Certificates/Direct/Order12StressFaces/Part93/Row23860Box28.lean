module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram186
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram217
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram231
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28.box23860_28_gram240

/-! # Gram checks for row 23860 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_28_gram9 : Tree 12 := .split 16 0xa372432121303210ba644253703264b02130431032107385b051405121505310 1 11 (77208287836434) box23860_28_gram10 box23860_28_gram13
private theorem box23860_28_gram9_checked : box23860_28_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram9_run box23860_28_gram9_left_eq box23860_28_gram9_right_eq box23860_28_gram10_checked box23860_28_gram13_checked

def box23860_28_gram8 : Tree 12 := .split 12 0xa5b42130605265403240431061b5425340514321425354b1 0 5 (178492270946683) box23860_28_gram9 box23860_28_gram18
private theorem box23860_28_gram8_checked : box23860_28_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram8_run box23860_28_gram8_left_eq box23860_28_gram8_right_eq box23860_28_gram9_checked box23860_28_gram18_checked

def box23860_28_gram30 : Tree 12 := .split 21 0x71203210705275327132213032102130321021303210a5b470532130b720321073857032405121505310 1 11 (87970493520372) box23860_28_gram31 box23860_28_gram36
private theorem box23860_28_gram30_checked : box23860_28_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram29_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram30_run box23860_28_gram30_left_eq box23860_28_gram30_right_eq box23860_28_gram31_checked box23860_28_gram36_checked

def box23860_28_gram41 : Tree 12 := .split 2 0xa5b45310 1 11 (87970493520372) box23860_28_gram42 box23860_28_gram49
private theorem box23860_28_gram41_checked : box23860_28_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram29_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram41_run box23860_28_gram41_left_eq box23860_28_gram41_right_eq box23860_28_gram42_checked box23860_28_gram49_checked

def box23860_28_gram29 : Tree 12 := .split 6 0x6052654164b061b061b5b051 0 5 (178492270946683) box23860_28_gram30 box23860_28_gram41
private theorem box23860_28_gram29_checked : box23860_28_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram29_run box23860_28_gram29_left_eq box23860_28_gram29_right_eq box23860_28_gram30_checked box23860_28_gram41_checked

def box23860_28_gram7 : Tree 12 := .split 1 0x4251 1 11 (82589390678403) box23860_28_gram8 box23860_28_gram29
private theorem box23860_28_gram7_checked : box23860_28_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram7_run box23860_28_gram7_left_eq box23860_28_gram7_right_eq box23860_28_gram8_checked box23860_28_gram29_checked

def box23860_28_gram69 : Tree 12 := .split 3 0x435195305310 1 11 (77208287836434) box23860_28_gram70 box23860_28_gram73
private theorem box23860_28_gram69_checked : box23860_28_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram57_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram69_run box23860_28_gram69_left_eq box23860_28_gram69_right_eq box23860_28_gram70_checked box23860_28_gram73_checked

def box23860_28_gram57 : Tree 12 := .split 1 0xa5b4 0 5 (198927226174920) box23860_28_gram58 box23860_28_gram69
private theorem box23860_28_gram57_checked : box23860_28_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram56_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram57_run box23860_28_gram57_left_eq box23860_28_gram57_right_eq box23860_28_gram58_checked box23860_28_gram69_checked

def box23860_28_gram81 : Tree 12 := .split 4 0x65b0b05195305310 1 11 (87970493520372) box23860_28_gram82 box23860_28_gram89
private theorem box23860_28_gram81_checked : box23860_28_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram80_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram81_run box23860_28_gram81_left_eq box23860_28_gram81_right_eq box23860_28_gram82_checked box23860_28_gram89_checked

def box23860_28_gram96 : Tree 12 := .split 2 0x95305310 1 11 (87970493520372) box23860_28_gram97 box23860_28_gram104
private theorem box23860_28_gram96_checked : box23860_28_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram80_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram96_run box23860_28_gram96_left_eq box23860_28_gram96_right_eq box23860_28_gram97_checked box23860_28_gram104_checked

def box23860_28_gram80 : Tree 12 := .split 1 0xa5b4 0 5 (198927226174920) box23860_28_gram81 box23860_28_gram96
private theorem box23860_28_gram80_checked : box23860_28_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram56_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram80_run box23860_28_gram80_left_eq box23860_28_gram80_right_eq box23860_28_gram81_checked box23860_28_gram96_checked

def box23860_28_gram56 : Tree 12 := .split 1 0x61b5 1 11 (82589390678403) box23860_28_gram57 box23860_28_gram80
private theorem box23860_28_gram56_checked : box23860_28_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram56_run box23860_28_gram56_left_eq box23860_28_gram56_right_eq box23860_28_gram57_checked box23860_28_gram80_checked

def box23860_28_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (188709748560802) box23860_28_gram7 box23860_28_gram56
private theorem box23860_28_gram6_checked : box23860_28_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram6_run box23860_28_gram6_left_eq box23860_28_gram6_right_eq box23860_28_gram7_checked box23860_28_gram56_checked

def box23860_28_gram121 : Tree 12 := .split 7 0x8432a5b482534351425121505310 1 11 (98732699204311) box23860_28_gram122 box23860_28_gram129
private theorem box23860_28_gram121_checked : box23860_28_gram121.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram113_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram121_run box23860_28_gram121_left_eq box23860_28_gram121_right_eq box23860_28_gram122_checked box23860_28_gram129_checked

def box23860_28_gram113 : Tree 12 := .split 3 0x4310405154b1 0 5 (178492270946683) box23860_28_gram114 box23860_28_gram121
private theorem box23860_28_gram113_checked : box23860_28_gram113.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram112_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram113_run box23860_28_gram113_left_eq box23860_28_gram113_right_eq box23860_28_gram114_checked box23860_28_gram121_checked

def box23860_28_gram134 : Tree 12 := .split 8 0xa5b4ba64605264b0405161b554b1b051 0 5 (178492270946683) box23860_28_gram135 box23860_28_gram138
private theorem box23860_28_gram134_checked : box23860_28_gram134.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram112_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram134_run box23860_28_gram134_left_eq box23860_28_gram134_right_eq box23860_28_gram135_checked box23860_28_gram138_checked

def box23860_28_gram112 : Tree 12 := .split 4 0x651061b061b5b051 1 11 (104113802046281) box23860_28_gram113 box23860_28_gram134
private theorem box23860_28_gram112_checked : box23860_28_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram111_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram112_run box23860_28_gram112_left_eq box23860_28_gram112_right_eq box23860_28_gram113_checked box23860_28_gram134_checked

def box23860_28_gram145 : Tree 12 := .split 6 0xa541a1436052435165405310 1 11 (98732699204311) box23860_28_gram146 box23860_28_gram153
private theorem box23860_28_gram145_checked : box23860_28_gram145.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram144_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram145_run box23860_28_gram145_left_eq box23860_28_gram145_right_eq box23860_28_gram146_checked box23860_28_gram153_checked

def box23860_28_gram160 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (98732699204311) box23860_28_gram161 box23860_28_gram168
private theorem box23860_28_gram160_checked : box23860_28_gram160.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram144_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram160_run box23860_28_gram160_left_eq box23860_28_gram160_right_eq box23860_28_gram161_checked box23860_28_gram168_checked

def box23860_28_gram144 : Tree 12 := .split 1 0x54b1 0 5 (198927226174920) box23860_28_gram145 box23860_28_gram160
private theorem box23860_28_gram144_checked : box23860_28_gram144.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram143_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram144_run box23860_28_gram144_left_eq box23860_28_gram144_right_eq box23860_28_gram145_checked box23860_28_gram160_checked

def box23860_28_gram185 : Tree 12 := .split 3 0x845343515310 1 11 (109494904888250) box23860_28_gram186 box23860_28_gram193
private theorem box23860_28_gram185_checked : box23860_28_gram185.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram175_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram185_run box23860_28_gram185_left_eq box23860_28_gram185_right_eq box23860_28_gram186_checked box23860_28_gram193_checked

def box23860_28_gram175 : Tree 12 := .split 2 0xa5b454b1 0 5 (198927226174920) box23860_28_gram176 box23860_28_gram185
private theorem box23860_28_gram175_checked : box23860_28_gram175.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram143_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram175_run box23860_28_gram175_left_eq box23860_28_gram175_right_eq box23860_28_gram176_checked box23860_28_gram185_checked

def box23860_28_gram143 : Tree 12 := .split 0 0x0 1 11 (104113802046281) box23860_28_gram144 box23860_28_gram175
private theorem box23860_28_gram143_checked : box23860_28_gram143.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram111_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram143_run box23860_28_gram143_left_eq box23860_28_gram143_right_eq box23860_28_gram144_checked box23860_28_gram175_checked

def box23860_28_gram111 : Tree 12 := .split 1 0x4381 0 5 (188709748560802) box23860_28_gram112 box23860_28_gram143
private theorem box23860_28_gram111_checked : box23860_28_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram111_run box23860_28_gram111_left_eq box23860_28_gram111_right_eq box23860_28_gram112_checked box23860_28_gram143_checked

def box23860_28_gram5 : Tree 12 := .split 0 0x0 1 11 (93351596362342) box23860_28_gram6 box23860_28_gram111
private theorem box23860_28_gram5_checked : box23860_28_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram5_run box23860_28_gram5_left_eq box23860_28_gram5_right_eq box23860_28_gram6_checked box23860_28_gram111_checked

def box23860_28_gram3 : Tree 12 := .split 0 0x0 0 5 (168274793332565) box23860_28_gram4 box23860_28_gram5
private theorem box23860_28_gram3_checked : box23860_28_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram3_run box23860_28_gram3_left_eq box23860_28_gram3_right_eq box23860_28_gram4_checked box23860_28_gram5_checked

def box23860_28_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (71827184994465) box23860_28_gram2 box23860_28_gram3
private theorem box23860_28_gram1_checked : box23860_28_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram1_run box23860_28_gram1_left_eq box23860_28_gram1_right_eq box23860_28_gram2_checked box23860_28_gram3_checked

def box23860_28_gram211 : Tree 12 := .split 2 0xa5b454b1 0 5 (198927226174920) box23860_28_gram212 box23860_28_gram217
private theorem box23860_28_gram211_checked : box23860_28_gram211.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram210_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram211_run box23860_28_gram211_left_eq box23860_28_gram211_right_eq box23860_28_gram212_checked box23860_28_gram217_checked

def box23860_28_gram210 : Tree 12 := .split 2 0x73855310 1 11 (125638213414158) box23860_28_gram211 box23860_28_gram224
private theorem box23860_28_gram210_checked : box23860_28_gram210.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram202_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram210_run box23860_28_gram210_left_eq box23860_28_gram210_right_eq box23860_28_gram211_checked box23860_28_gram224_checked

def box23860_28_gram202 : Tree 12 := .split 3 0x61b5654054b1 0 5 (188709748560802) box23860_28_gram203 box23860_28_gram210
private theorem box23860_28_gram202_checked : box23860_28_gram202.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram201_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram202_run box23860_28_gram202_left_eq box23860_28_gram202_right_eq box23860_28_gram203_checked box23860_28_gram210_checked

def box23860_28_gram201 : Tree 12 := .split 0 0x0 1 11 (136400419098097) box23860_28_gram202 box23860_28_gram231
private theorem box23860_28_gram201_checked : box23860_28_gram201.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram199_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram201_run box23860_28_gram201_left_eq box23860_28_gram201_right_eq box23860_28_gram202_checked box23860_28_gram231_checked

def box23860_28_gram199 : Tree 12 := .split 0 0x0 0 5 (168274793332565) box23860_28_gram200 box23860_28_gram201
private theorem box23860_28_gram199_checked : box23860_28_gram199.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram198_left = true :=
  Tree.checkToFrom_split_eq box23860_28_gram199_run box23860_28_gram199_left_eq box23860_28_gram199_right_eq box23860_28_gram200_checked box23860_28_gram201_checked

def box23860_28_gram198 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (157924830465975) box23860_28_gram199 box23860_28_gram240
private theorem box23860_28_gram198_checked : box23860_28_gram198.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_28_gram198_run box23860_28_gram198_left_eq box23860_28_gram198_right_eq box23860_28_gram199_checked box23860_28_gram240_checked

def box23860_28_gram0 : Tree 12 := .split 6 0x215321303210215321303210 1 11 (114876007730220) box23860_28_gram1 box23860_28_gram198
private theorem box23860_28_gram0_checked : box23860_28_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_28_start = true :=
  Tree.checkToFrom_split_eq box23860_28_gram0_run box23860_28_gram0_left_eq box23860_28_gram0_right_eq box23860_28_gram1_checked box23860_28_gram198_checked

def box23860_28 : CoherenceTree 12 := .box box23860_28_gram0

theorem box23860_28_checked : box23860_28.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (208959985835573, 209144703789039) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209144703789039)) (t := box23860_28_gram0)
    box23860_28_start_eq box23860_28_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
