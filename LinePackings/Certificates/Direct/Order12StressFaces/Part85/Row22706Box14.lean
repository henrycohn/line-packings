module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram165
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.box22706_14_gram168

/-! # Gram checks for row 22706 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_14_gram17 : Tree 12 := .split 38 0xb29692a390a3b9a2605264906540b296b9a260526490a9406540b29692a390a3b9a26052b296b9a26490a9406540b2a692a390a3a25332a0a940a64090a3a253a051a3416490a15443514051 0 5 (201780181939121) box22706_14_gram18 box22706_14_gram19
private theorem box22706_14_gram17_checked : box22706_14_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram17_run box22706_14_gram17_left_eq box22706_14_gram17_right_eq box22706_14_gram18_checked box22706_14_gram19_checked

def box22706_14_gram24 : Tree 12 := .split 3 0x6490a1544051 0 5 (201780181939121) box22706_14_gram25 box22706_14_gram32
private theorem box22706_14_gram24_checked : box22706_14_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram24_run box22706_14_gram24_left_eq box22706_14_gram24_right_eq box22706_14_gram25_checked box22706_14_gram32_checked

def box22706_14_gram16 : Tree 12 := .split 4 0xa732a253a3515310 4 5 (82148290541766) box22706_14_gram17 box22706_14_gram24
private theorem box22706_14_gram16_checked : box22706_14_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram16_run box22706_14_gram16_left_eq box22706_14_gram16_right_eq box22706_14_gram17_checked box22706_14_gram24_checked

def box22706_14_gram8 : Tree 12 := .split 1 0xa154 0 5 (194230942135736) box22706_14_gram9 box22706_14_gram16
private theorem box22706_14_gram8_checked : box22706_14_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram8_run box22706_14_gram8_left_eq box22706_14_gram8_right_eq box22706_14_gram9_checked box22706_14_gram16_checked

def box22706_14_gram40 : Tree 12 := .split 4 0xa753753280515310 4 5 (101920599226204) box22706_14_gram41 box22706_14_gram46
private theorem box22706_14_gram40_checked : box22706_14_gram40.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram40_run box22706_14_gram40_left_eq box22706_14_gram40_right_eq box22706_14_gram41_checked box22706_14_gram46_checked

def box22706_14_gram69 : Tree 12 := .split 6 0x807370a4a051a754a1544051 0 5 (201780181939121) box22706_14_gram70 box22706_14_gram77
private theorem box22706_14_gram69_checked : box22706_14_gram69.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram69_run box22706_14_gram69_left_eq box22706_14_gram69_right_eq box22706_14_gram70_checked box22706_14_gram77_checked

def box22706_14_gram53 : Tree 12 := .split 11 0x7532321021533210a75321537532a351325021505310 4 5 (101920599226204) box22706_14_gram54 box22706_14_gram69
private theorem box22706_14_gram53_checked : box22706_14_gram53.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram53_run box22706_14_gram53_left_eq box22706_14_gram53_right_eq box22706_14_gram54_checked box22706_14_gram69_checked

def box22706_14_gram39 : Tree 12 := .split 0 0x0 0 5 (194230942135736) box22706_14_gram40 box22706_14_gram53
private theorem box22706_14_gram39_checked : box22706_14_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram39_run box22706_14_gram39_left_eq box22706_14_gram39_right_eq box22706_14_gram40_checked box22706_14_gram53_checked

def box22706_14_gram7 : Tree 12 := .split 0 0x0 4 5 (92034444883985) box22706_14_gram8 box22706_14_gram39
private theorem box22706_14_gram7_checked : box22706_14_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram7_run box22706_14_gram7_left_eq box22706_14_gram7_right_eq box22706_14_gram8_checked box22706_14_gram39_checked

def box22706_14_gram3 : Tree 12 := .split 3 0xa341a1544351 0 5 (179132462528967) box22706_14_gram4 box22706_14_gram7
private theorem box22706_14_gram3_checked : box22706_14_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram3_run box22706_14_gram3_left_eq box22706_14_gram3_right_eq box22706_14_gram4_checked box22706_14_gram7_checked

def box22706_14_gram1 : Tree 12 := .split 11 0x21303210215321303210215321303210a27595a42153 4 5 (72262136199548) box22706_14_gram2 box22706_14_gram3
private theorem box22706_14_gram1_checked : box22706_14_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram1_run box22706_14_gram1_left_eq box22706_14_gram1_right_eq box22706_14_gram2_checked box22706_14_gram3_checked

def box22706_14_gram91 : Tree 12 := .split 10 0x64903210a7436052a35180514051215065405310 4 5 (120713702512064) box22706_14_gram92 box22706_14_gram97
private theorem box22706_14_gram91_checked : box22706_14_gram91.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram91_run box22706_14_gram91_left_eq box22706_14_gram91_right_eq box22706_14_gram92_checked box22706_14_gram97_checked

def box22706_14_gram114 : Tree 12 := .split 3 0xa743a351a154 0 5 (201780181939121) box22706_14_gram115 box22706_14_gram120
private theorem box22706_14_gram114_checked : box22706_14_gram114.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram114_run box22706_14_gram114_left_eq box22706_14_gram114_right_eq box22706_14_gram115_checked box22706_14_gram120_checked

def box22706_14_gram102 : Tree 12 := .split 3 0x7532a3515310 4 5 (120713702512064) box22706_14_gram103 box22706_14_gram114
private theorem box22706_14_gram102_checked : box22706_14_gram102.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram102_run box22706_14_gram102_left_eq box22706_14_gram102_right_eq box22706_14_gram103_checked box22706_14_gram114_checked

def box22706_14_gram90 : Tree 12 := .split 3 0xa354a1544351 0 5 (194230942135736) box22706_14_gram91 box22706_14_gram102
private theorem box22706_14_gram90_checked : box22706_14_gram90.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram90_run box22706_14_gram90_left_eq box22706_14_gram90_right_eq box22706_14_gram91_checked box22706_14_gram102_checked

def box22706_14_gram136 : Tree 12 := .split 5 0x9541a354a15491434351 0 5 (201780181939121) box22706_14_gram137 box22706_14_gram142
private theorem box22706_14_gram136_checked : box22706_14_gram136.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram135_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram136_run box22706_14_gram136_left_eq box22706_14_gram136_right_eq box22706_14_gram137_checked box22706_14_gram142_checked

def box22706_14_gram135 : Tree 12 := .split 1 0x5310 4 5 (138527600399347) box22706_14_gram136 box22706_14_gram149
private theorem box22706_14_gram135_checked : box22706_14_gram135.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram135_run box22706_14_gram135_left_eq box22706_14_gram135_right_eq box22706_14_gram136_checked box22706_14_gram149_checked

def box22706_14_gram127 : Tree 12 := .split 1 0xa240 0 5 (194230942135736) box22706_14_gram128 box22706_14_gram135
private theorem box22706_14_gram127_checked : box22706_14_gram127.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram127_run box22706_14_gram127_left_eq box22706_14_gram127_right_eq box22706_14_gram128_checked box22706_14_gram135_checked

def box22706_14_gram89 : Tree 12 := .split 1 0xa051 4 5 (129620651455706) box22706_14_gram90 box22706_14_gram127
private theorem box22706_14_gram89_checked : box22706_14_gram89.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram89_run box22706_14_gram89_left_eq box22706_14_gram89_right_eq box22706_14_gram90_checked box22706_14_gram127_checked

def box22706_14_gram85 : Tree 12 := .split 6 0xa3416490a154435140519541 0 5 (179132462528967) box22706_14_gram86 box22706_14_gram89
private theorem box22706_14_gram85_checked : box22706_14_gram85.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram85_run box22706_14_gram85_left_eq box22706_14_gram85_right_eq box22706_14_gram86_checked box22706_14_gram89_checked

def box22706_14_gram161 : Tree 12 := .split 7 0x809371a49874a7549754a1549541 0 5 (196242849593989) box22706_14_gram162 box22706_14_gram165
private theorem box22706_14_gram161_checked : box22706_14_gram161.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram160_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram161_run box22706_14_gram161_left_eq box22706_14_gram161_right_eq box22706_14_gram162_checked box22706_14_gram165_checked

def box22706_14_gram160 : Tree 12 := .split 0 0x0 4 5 (163439209585111) box22706_14_gram161 box22706_14_gram168
private theorem box22706_14_gram160_checked : box22706_14_gram160.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram156_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram160_run box22706_14_gram160_left_eq box22706_14_gram160_right_eq box22706_14_gram161_checked box22706_14_gram168_checked

def box22706_14_gram156 : Tree 12 := .split 98 0x548797857194957497548093985342539143753285715371435140519541503143903240843054879785719495749754809398534253914375328571537143514051954143903240843054879785719495749754809398534253753285715371405195414390324084305487978571949574975442539143753243514051954143903240843054879785753240519541439032408430548780939853405195414390843054879875847595744253914375324351405195415487a3419140843043754390 0 5 (183156277445472) box22706_14_gram157 box22706_14_gram160
private theorem box22706_14_gram156_checked : box22706_14_gram156.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram156_run box22706_14_gram156_left_eq box22706_14_gram156_right_eq box22706_14_gram157_checked box22706_14_gram160_checked

def box22706_14_gram84 : Tree 12 := .split 4 0x2130321021533210 4 5 (147434549342989) box22706_14_gram85 box22706_14_gram156
private theorem box22706_14_gram84_checked : box22706_14_gram84.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram84_run box22706_14_gram84_left_eq box22706_14_gram84_right_eq box22706_14_gram85_checked box22706_14_gram156_checked

def box22706_14_gram0 : Tree 12 := .split 11 0x50315021213032102153857153717351325185312130 4 5 (111806753568423) box22706_14_gram1 box22706_14_gram84
private theorem box22706_14_gram0_checked : box22706_14_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_start = true :=
  Tree.checkToFrom_split_eq box22706_14_gram0_run box22706_14_gram0_left_eq box22706_14_gram0_right_eq box22706_14_gram1_checked box22706_14_gram84_checked

def box22706_14 : CoherenceTree 12 := .box box22706_14_gram0

theorem box22706_14_checked : box22706_14.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22706_14_gram0)
    box22706_14_start_eq box22706_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
