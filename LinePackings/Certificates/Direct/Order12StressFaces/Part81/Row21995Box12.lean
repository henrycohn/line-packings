module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram201
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram276
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram296
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram318
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram333
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram361
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.box21995_12_gram380

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_12_gram13 : Tree 12 := .split 10 0x213032102130b72032107385b251b05121505310 1 11 (59792940610039) box21995_12_gram14 box21995_12_gram19
private theorem box21995_12_gram13_checked : box21995_12_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram13_run box21995_12_gram13_left_eq box21995_12_gram13_right_eq box21995_12_gram14_checked box21995_12_gram19_checked

def box21995_12_gram12 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box21995_12_gram13 box21995_12_gram28
private theorem box21995_12_gram12_checked : box21995_12_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram12_run box21995_12_gram12_left_eq box21995_12_gram12_right_eq box21995_12_gram13_checked box21995_12_gram28_checked

def box21995_12_gram4 : Tree 12 := .split 11 0x21537032213032102130321021533210738521535310 1 11 (48724680901512) box21995_12_gram5 box21995_12_gram12
private theorem box21995_12_gram4_checked : box21995_12_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram4_run box21995_12_gram4_left_eq box21995_12_gram4_right_eq box21995_12_gram5_checked box21995_12_gram12_checked

def box21995_12_gram2 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box21995_12_gram3 box21995_12_gram4
private theorem box21995_12_gram2_checked : box21995_12_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram2_run box21995_12_gram2_left_eq box21995_12_gram2_right_eq box21995_12_gram3_checked box21995_12_gram4_checked

def box21995_12_gram61 : Tree 12 := .split 0 0x0 0 5 (176368198323610) box21995_12_gram62 box21995_12_gram69
private theorem box21995_12_gram61_checked : box21995_12_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram61_run box21995_12_gram61_left_eq box21995_12_gram61_right_eq box21995_12_gram62_checked box21995_12_gram69_checked

def box21995_12_gram45 : Tree 12 := .split 0 0x0 1 11 (81929460027094) box21995_12_gram46 box21995_12_gram61
private theorem box21995_12_gram45_checked : box21995_12_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram45_run box21995_12_gram45_left_eq box21995_12_gram45_right_eq box21995_12_gram46_checked box21995_12_gram61_checked

def box21995_12_gram96 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram97 box21995_12_gram108
private theorem box21995_12_gram96_checked : box21995_12_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram96_run box21995_12_gram96_left_eq box21995_12_gram96_right_eq box21995_12_gram97_checked box21995_12_gram108_checked

def box21995_12_gram82 : Tree 12 := .split 0 0x0 1 11 (81929460027094) box21995_12_gram83 box21995_12_gram96
private theorem box21995_12_gram82_checked : box21995_12_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram82_run box21995_12_gram82_left_eq box21995_12_gram82_right_eq box21995_12_gram83_checked box21995_12_gram96_checked

def box21995_12_gram44 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box21995_12_gram45 box21995_12_gram82
private theorem box21995_12_gram44_checked : box21995_12_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram44_run box21995_12_gram44_left_eq box21995_12_gram44_right_eq box21995_12_gram45_checked box21995_12_gram82_checked

def box21995_12_gram117 : Tree 12 := .split 0 0x0 0 5 (176368198323610) box21995_12_gram118 box21995_12_gram129
private theorem box21995_12_gram117_checked : box21995_12_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram116_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram117_run box21995_12_gram117_left_eq box21995_12_gram117_right_eq box21995_12_gram118_checked box21995_12_gram129_checked

def box21995_12_gram160 : Tree 12 := .split 0 0x0 1 11 (109600109298412) box21995_12_gram161 box21995_12_gram176
private theorem box21995_12_gram160_checked : box21995_12_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram148_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram160_run box21995_12_gram160_left_eq box21995_12_gram160_right_eq box21995_12_gram161_checked box21995_12_gram176_checked

def box21995_12_gram148 : Tree 12 := .split 0 0x0 0 5 (176368198323610) box21995_12_gram149 box21995_12_gram160
private theorem box21995_12_gram148_checked : box21995_12_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram116_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram148_run box21995_12_gram148_left_eq box21995_12_gram148_right_eq box21995_12_gram149_checked box21995_12_gram160_checked

def box21995_12_gram116 : Tree 12 := .split 0 0x0 1 11 (104065979444148) box21995_12_gram117 box21995_12_gram148
private theorem box21995_12_gram116_checked : box21995_12_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram116_run box21995_12_gram116_left_eq box21995_12_gram116_right_eq box21995_12_gram117_checked box21995_12_gram148_checked

def box21995_12_gram193 : Tree 12 := .split 0 0x0 1 11 (98531849589884) box21995_12_gram194 box21995_12_gram201
private theorem box21995_12_gram193_checked : box21995_12_gram193.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram192_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram193_run box21995_12_gram193_left_eq box21995_12_gram193_right_eq box21995_12_gram194_checked box21995_12_gram201_checked

def box21995_12_gram192 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram193 box21995_12_gram210
private theorem box21995_12_gram192_checked : box21995_12_gram192.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram191_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram192_run box21995_12_gram192_left_eq box21995_12_gram192_right_eq box21995_12_gram193_checked box21995_12_gram210_checked

def box21995_12_gram222 : Tree 12 := .split 0 0x0 1 11 (109600109298412) box21995_12_gram223 box21995_12_gram238
private theorem box21995_12_gram222_checked : box21995_12_gram222.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram221_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram222_run box21995_12_gram222_left_eq box21995_12_gram222_right_eq box21995_12_gram223_checked box21995_12_gram238_checked

def box21995_12_gram221 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram222 box21995_12_gram253
private theorem box21995_12_gram221_checked : box21995_12_gram221.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram191_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram221_run box21995_12_gram221_left_eq box21995_12_gram221_right_eq box21995_12_gram222_checked box21995_12_gram253_checked

def box21995_12_gram191 : Tree 12 := .split 0 0x0 1 11 (104065979444148) box21995_12_gram192 box21995_12_gram221
private theorem box21995_12_gram191_checked : box21995_12_gram191.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram191_run box21995_12_gram191_left_eq box21995_12_gram191_right_eq box21995_12_gram192_checked box21995_12_gram221_checked

def box21995_12_gram115 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box21995_12_gram116 box21995_12_gram191
private theorem box21995_12_gram115_checked : box21995_12_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram115_run box21995_12_gram115_left_eq box21995_12_gram115_right_eq box21995_12_gram116_checked box21995_12_gram191_checked

def box21995_12_gram43 : Tree 12 := .split 0 0x0 1 11 (92997719735621) box21995_12_gram44 box21995_12_gram115
private theorem box21995_12_gram43_checked : box21995_12_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram43_run box21995_12_gram43_left_eq box21995_12_gram43_right_eq box21995_12_gram44_checked box21995_12_gram115_checked

def box21995_12_gram41 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box21995_12_gram42 box21995_12_gram43
private theorem box21995_12_gram41_checked : box21995_12_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram41_run box21995_12_gram41_left_eq box21995_12_gram41_right_eq box21995_12_gram42_checked box21995_12_gram43_checked

def box21995_12_gram1 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (70861200318567) box21995_12_gram2 box21995_12_gram41
private theorem box21995_12_gram1_checked : box21995_12_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram1_run box21995_12_gram1_left_eq box21995_12_gram1_right_eq box21995_12_gram2_checked box21995_12_gram41_checked

def box21995_12_gram288 : Tree 12 := .split 1 0x2150 1 11 (120668369006939) box21995_12_gram289 box21995_12_gram296
private theorem box21995_12_gram288_checked : box21995_12_gram288.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram280_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram288_run box21995_12_gram288_left_eq box21995_12_gram288_right_eq box21995_12_gram289_checked box21995_12_gram296_checked

def box21995_12_gram280 : Tree 12 := .split 0 0x0 0 5 (176368198323610) box21995_12_gram281 box21995_12_gram288
private theorem box21995_12_gram280_checked : box21995_12_gram280.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram279_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram280_run box21995_12_gram280_left_eq box21995_12_gram280_right_eq box21995_12_gram281_checked box21995_12_gram288_checked

def box21995_12_gram279 : Tree 12 := .split 0 0x0 1 11 (126202498861203) box21995_12_gram280 box21995_12_gram303
private theorem box21995_12_gram279_checked : box21995_12_gram279.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram278_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram279_run box21995_12_gram279_left_eq box21995_12_gram279_right_eq box21995_12_gram280_checked box21995_12_gram303_checked

def box21995_12_gram317 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram318 box21995_12_gram333
private theorem box21995_12_gram317_checked : box21995_12_gram317.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram316_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram317_run box21995_12_gram317_left_eq box21995_12_gram317_right_eq box21995_12_gram318_checked box21995_12_gram333_checked

def box21995_12_gram316 : Tree 12 := .split 0 0x0 1 11 (126202498861203) box21995_12_gram317 box21995_12_gram346
private theorem box21995_12_gram316_checked : box21995_12_gram316.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram278_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram316_run box21995_12_gram316_left_eq box21995_12_gram316_right_eq box21995_12_gram317_checked box21995_12_gram346_checked

def box21995_12_gram278 : Tree 12 := .split 0 0x0 0 5 (187108982191953) box21995_12_gram279 box21995_12_gram316
private theorem box21995_12_gram278_checked : box21995_12_gram278.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram277_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram278_run box21995_12_gram278_left_eq box21995_12_gram278_right_eq box21995_12_gram279_checked box21995_12_gram316_checked

def box21995_12_gram277 : Tree 12 := .split 0 0x0 1 11 (137270758569730) box21995_12_gram278 box21995_12_gram361
private theorem box21995_12_gram277_checked : box21995_12_gram277.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram275_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram277_run box21995_12_gram277_left_eq box21995_12_gram277_right_eq box21995_12_gram278_checked box21995_12_gram361_checked

def box21995_12_gram275 : Tree 12 := .split 0 0x0 0 5 (165627414455267) box21995_12_gram276 box21995_12_gram277
private theorem box21995_12_gram275_checked : box21995_12_gram275.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram274_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram275_run box21995_12_gram275_left_eq box21995_12_gram275_right_eq box21995_12_gram276_checked box21995_12_gram277_checked

def box21995_12_gram274 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (159407277986785) box21995_12_gram275 box21995_12_gram380
private theorem box21995_12_gram274_checked : box21995_12_gram274.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram274_run box21995_12_gram274_left_eq box21995_12_gram274_right_eq box21995_12_gram275_checked box21995_12_gram380_checked

def box21995_12_gram0 : Tree 12 := .split 8 0x80515021213032102153213032102153 1 11 (115134239152676) box21995_12_gram1 box21995_12_gram274
private theorem box21995_12_gram0_checked : box21995_12_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_start = true :=
  Tree.checkToFrom_split_eq box21995_12_gram0_run box21995_12_gram0_left_eq box21995_12_gram0_right_eq box21995_12_gram1_checked box21995_12_gram274_checked

def box21995_12 : CoherenceTree 12 := .box box21995_12_gram0

theorem box21995_12_checked : box21995_12.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21995_12_gram0)
    box21995_12_start_eq box21995_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
