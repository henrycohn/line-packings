module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram254
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram326
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram331
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram356
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram399
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram406
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram414
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram451
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram482
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram485
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram525
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram558
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram583
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram607
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram632
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram662
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram677
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram710
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram739
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram790
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram817
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram871
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.box12112_20_gram890

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_20_gram76 : Tree 12 := .split 0 0x0 2 8 (-161851649837043) box12112_20_gram77 box12112_20_gram94
private theorem box12112_20_gram76_checked : box12112_20_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram76_run box12112_20_gram76_left_eq box12112_20_gram76_right_eq box12112_20_gram77_checked box12112_20_gram94_checked

def box12112_20_gram214 : Tree 12 := .split 1 0x2130 3 6 (-6172800511338) box12112_20_gram215 box12112_20_gram254
private theorem box12112_20_gram214_checked : box12112_20_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram214_run box12112_20_gram214_left_eq box12112_20_gram214_right_eq box12112_20_gram215_checked box12112_20_gram254_checked

def box12112_20_gram213 : Tree 12 := .split 0 0x0 2 3 (51095343690603) box12112_20_gram214 box12112_20_gram281
private theorem box12112_20_gram213_checked : box12112_20_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram213_run box12112_20_gram213_left_eq box12112_20_gram213_right_eq box12112_20_gram214_checked box12112_20_gram281_checked

def box12112_20_gram163 : Tree 12 := .split 1 0x6130 2 8 (-161851649837043) box12112_20_gram164 box12112_20_gram213
private theorem box12112_20_gram163_checked : box12112_20_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram163_run box12112_20_gram163_left_eq box12112_20_gram163_right_eq box12112_20_gram164_checked box12112_20_gram213_checked

def box12112_20_gram75 : Tree 12 := .split 1 0x6032 3 6 (-29932773919409) box12112_20_gram76 box12112_20_gram163
private theorem box12112_20_gram75_checked : box12112_20_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram75_run box12112_20_gram75_left_eq box12112_20_gram75_right_eq box12112_20_gram76_checked box12112_20_gram163_checked

def box12112_20_gram74 : Tree 12 := .split 1 0x3280 2 3 (77784968516956) box12112_20_gram75 box12112_20_gram326
private theorem box12112_20_gram74_checked : box12112_20_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram74_run box12112_20_gram74_left_eq box12112_20_gram74_right_eq box12112_20_gram75_checked box12112_20_gram326_checked

def box12112_20_gram330 : Tree 12 := .split 0 0x0 2 3 (56573398103085) box12112_20_gram331 box12112_20_gram356
private theorem box12112_20_gram330_checked : box12112_20_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram329_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram330_run box12112_20_gram330_left_eq box12112_20_gram330_right_eq box12112_20_gram331_checked box12112_20_gram356_checked

def box12112_20_gram329 : Tree 12 := .split 2 0xb2637263 2 8 (-70221029188515) box12112_20_gram330 box12112_20_gram399
private theorem box12112_20_gram329_checked : box12112_20_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram328_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram329_run box12112_20_gram329_left_eq box12112_20_gram329_right_eq box12112_20_gram330_checked box12112_20_gram399_checked

def box12112_20_gram413 : Tree 12 := .split 2 0x61306032 3 6 (-6172800511338) box12112_20_gram414 box12112_20_gram451
private theorem box12112_20_gram413_checked : box12112_20_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram413_run box12112_20_gram413_left_eq box12112_20_gram413_right_eq box12112_20_gram414_checked box12112_20_gram451_checked

def box12112_20_gram405 : Tree 12 := .split 0 0x0 2 3 (56573398103085) box12112_20_gram406 box12112_20_gram413
private theorem box12112_20_gram405_checked : box12112_20_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram405_run box12112_20_gram405_left_eq box12112_20_gram405_right_eq box12112_20_gram406_checked box12112_20_gram413_checked

def box12112_20_gram404 : Tree 12 := .split 1 0x6130 2 8 (-70221029188515) box12112_20_gram405 box12112_20_gram482
private theorem box12112_20_gram404_checked : box12112_20_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram328_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram404_run box12112_20_gram404_left_eq box12112_20_gram404_right_eq box12112_20_gram405_checked box12112_20_gram482_checked

def box12112_20_gram328 : Tree 12 := .split 1 0x6032 3 6 (-29932773919409) box12112_20_gram329 box12112_20_gram404
private theorem box12112_20_gram328_checked : box12112_20_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram328_run box12112_20_gram328_left_eq box12112_20_gram328_right_eq box12112_20_gram329_checked box12112_20_gram404_checked

def box12112_20_gram327 : Tree 12 := .split 1 0x4285 2 3 (88741077341920) box12112_20_gram328 box12112_20_gram485
private theorem box12112_20_gram327_checked : box12112_20_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram327_run box12112_20_gram327_left_eq box12112_20_gram327_right_eq box12112_20_gram328_checked box12112_20_gram485_checked

def box12112_20_gram73 : Tree 12 := .split 0 0x0 2 8 (-116036339512779) box12112_20_gram74 box12112_20_gram327
private theorem box12112_20_gram73_checked : box12112_20_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram73_run box12112_20_gram73_left_eq box12112_20_gram73_right_eq box12112_20_gram74_checked box12112_20_gram327_checked

def box12112_20_gram1 : Tree 12 := .split 0 0x0 3 6 (-77452720735552) box12112_20_gram2 box12112_20_gram73
private theorem box12112_20_gram1_checked : box12112_20_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram1_run box12112_20_gram1_left_eq box12112_20_gram1_right_eq box12112_20_gram2_checked box12112_20_gram73_checked

def box12112_20_gram557 : Tree 12 := .split 1 0x2130 3 6 (41347146304805) box12112_20_gram558 box12112_20_gram583
private theorem box12112_20_gram557_checked : box12112_20_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram556_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram557_run box12112_20_gram557_left_eq box12112_20_gram557_right_eq box12112_20_gram558_checked box12112_20_gram583_checked

def box12112_20_gram606 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (41347146304805) box12112_20_gram607 box12112_20_gram632
private theorem box12112_20_gram606_checked : box12112_20_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram556_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram606_run box12112_20_gram606_left_eq box12112_20_gram606_right_eq box12112_20_gram607_checked box12112_20_gram632_checked

def box12112_20_gram556 : Tree 12 := .split 0 0x0 2 3 (51095343690603) box12112_20_gram557 box12112_20_gram606
private theorem box12112_20_gram556_checked : box12112_20_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram556_run box12112_20_gram556_left_eq box12112_20_gram556_right_eq box12112_20_gram557_checked box12112_20_gram606_checked

def box12112_20_gram524 : Tree 12 := .split 2 0x61306032 2 8 (-161851649837043) box12112_20_gram525 box12112_20_gram556
private theorem box12112_20_gram524_checked : box12112_20_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram523_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram524_run box12112_20_gram524_left_eq box12112_20_gram524_right_eq box12112_20_gram525_checked box12112_20_gram556_checked

def box12112_20_gram661 : Tree 12 := .split 1 0x6130 2 8 (-161851649837043) box12112_20_gram662 box12112_20_gram677
private theorem box12112_20_gram661_checked : box12112_20_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram523_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram661_run box12112_20_gram661_left_eq box12112_20_gram661_right_eq box12112_20_gram662_checked box12112_20_gram677_checked

def box12112_20_gram523 : Tree 12 := .split 0 0x0 3 6 (65107119712877) box12112_20_gram524 box12112_20_gram661
private theorem box12112_20_gram523_checked : box12112_20_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram522_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram523_run box12112_20_gram523_left_eq box12112_20_gram523_right_eq box12112_20_gram524_checked box12112_20_gram661_checked

def box12112_20_gram522 : Tree 12 := .split 1 0x3280 2 3 (77784968516956) box12112_20_gram523 box12112_20_gram710
private theorem box12112_20_gram522_checked : box12112_20_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram521_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram522_run box12112_20_gram522_left_eq box12112_20_gram522_right_eq box12112_20_gram523_checked box12112_20_gram710_checked

def box12112_20_gram738 : Tree 12 := .split 0 0x0 3 6 (65107119712877) box12112_20_gram739 box12112_20_gram790
private theorem box12112_20_gram738_checked : box12112_20_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram737_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram738_run box12112_20_gram738_left_eq box12112_20_gram738_right_eq box12112_20_gram739_checked box12112_20_gram790_checked

def box12112_20_gram737 : Tree 12 := .split 1 0x4285 2 3 (88910632826944) box12112_20_gram738 box12112_20_gram817
private theorem box12112_20_gram737_checked : box12112_20_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram521_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram737_run box12112_20_gram737_left_eq box12112_20_gram737_right_eq box12112_20_gram738_checked box12112_20_gram817_checked

def box12112_20_gram521 : Tree 12 := .split 1 0x8673 2 8 (-116036339512779) box12112_20_gram522 box12112_20_gram737
private theorem box12112_20_gram521_checked : box12112_20_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram521_run box12112_20_gram521_left_eq box12112_20_gram521_right_eq box12112_20_gram522_checked box12112_20_gram737_checked

def box12112_20_gram870 : Tree 12 := .split 0 0x0 2 8 (-116036339512779) box12112_20_gram871 box12112_20_gram890
private theorem box12112_20_gram870_checked : box12112_20_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram520_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram870_run box12112_20_gram870_left_eq box12112_20_gram870_right_eq box12112_20_gram871_checked box12112_20_gram890_checked

def box12112_20_gram520 : Tree 12 := .split 0 0x0 3 6 (112627066529020) box12112_20_gram521 box12112_20_gram870
private theorem box12112_20_gram520_checked : box12112_20_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram520_run box12112_20_gram520_left_eq box12112_20_gram520_right_eq box12112_20_gram521_checked box12112_20_gram870_checked

def box12112_20_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (17587172896734) box12112_20_gram1 box12112_20_gram520
private theorem box12112_20_gram0_checked : box12112_20_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_start = true :=
  Tree.checkToFrom_split_eq box12112_20_gram0_run box12112_20_gram0_left_eq box12112_20_gram0_right_eq box12112_20_gram1_checked box12112_20_gram520_checked

def box12112_20 : CoherenceTree 12 := .box box12112_20_gram0

theorem box12112_20_checked : box12112_20.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (207482242207841, 207666960161307) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207666960161307)) (t := box12112_20_gram0)
    box12112_20_start_eq box12112_20_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
