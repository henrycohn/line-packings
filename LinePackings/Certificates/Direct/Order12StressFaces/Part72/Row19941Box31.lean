module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram254
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram299
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram315
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram332
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram345
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram349
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram356
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram371
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram376
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram393
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram418
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram430
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram445
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram456
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram507
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.box19941_31_gram538

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_31_gram43 : Tree 12 := .split 7 0x43b081b042b5b65240b1b731b031 3 11 (-131267027983806) box19941_31_gram44 box19941_31_gram51
private theorem box19941_31_gram43_checked : box19941_31_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram42_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram43_run box19941_31_gram43_left_eq box19941_31_gram43_right_eq box19941_31_gram44_checked box19941_31_gram51_checked

def box19941_31_gram42 : Tree 12 := .split 0 0x0 1 11 (41630651223080) box19941_31_gram43 box19941_31_gram58
private theorem box19941_31_gram42_checked : box19941_31_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram42_run box19941_31_gram42_left_eq box19941_31_gram42_right_eq box19941_31_gram43_checked box19941_31_gram58_checked

def box19941_31_gram16 : Tree 12 := .split 0 0x0 4 11 (52835198318171) box19941_31_gram17 box19941_31_gram42
private theorem box19941_31_gram16_checked : box19941_31_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram8_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram16_run box19941_31_gram16_left_eq box19941_31_gram16_right_eq box19941_31_gram17_checked box19941_31_gram42_checked

def box19941_31_gram8 : Tree 12 := .split 2 0xb052b251 3 11 (-142471575078896) box19941_31_gram9 box19941_31_gram16
private theorem box19941_31_gram8_checked : box19941_31_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram7_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram8_run box19941_31_gram8_left_eq box19941_31_gram8_right_eq box19941_31_gram9_checked box19941_31_gram16_checked

def box19941_31_gram74 : Tree 12 := .split 0 0x0 1 11 (64039745413261) box19941_31_gram75 box19941_31_gram96
private theorem box19941_31_gram74_checked : box19941_31_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram74_run box19941_31_gram74_left_eq box19941_31_gram74_right_eq box19941_31_gram75_checked box19941_31_gram96_checked

def box19941_31_gram111 : Tree 12 := .split 0 0x0 1 11 (64039745413261) box19941_31_gram112 box19941_31_gram129
private theorem box19941_31_gram111_checked : box19941_31_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram111_run box19941_31_gram111_left_eq box19941_31_gram111_right_eq box19941_31_gram112_checked box19941_31_gram129_checked

def box19941_31_gram73 : Tree 12 := .split 0 0x0 4 11 (52835198318171) box19941_31_gram74 box19941_31_gram111
private theorem box19941_31_gram73_checked : box19941_31_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram73_run box19941_31_gram73_left_eq box19941_31_gram73_right_eq box19941_31_gram74_checked box19941_31_gram111_checked

def box19941_31_gram71 : Tree 12 := .split 0 0x0 3 11 (-142471575078896) box19941_31_gram72 box19941_31_gram73
private theorem box19941_31_gram71_checked : box19941_31_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram71_run box19941_31_gram71_left_eq box19941_31_gram71_right_eq box19941_31_gram72_checked box19941_31_gram73_checked

def box19941_31_gram7 : Tree 12 := .split 0 0x0 1 11 (52835198318171) box19941_31_gram8 box19941_31_gram71
private theorem box19941_31_gram7_checked : box19941_31_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram7_run box19941_31_gram7_left_eq box19941_31_gram7_right_eq box19941_31_gram8_checked box19941_31_gram71_checked

def box19941_31_gram6 : Tree 12 := .split 0 0x0 4 11 (75244292508352) box19941_31_gram7 box19941_31_gram148
private theorem box19941_31_gram6_checked : box19941_31_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram6_run box19941_31_gram6_left_eq box19941_31_gram6_right_eq box19941_31_gram7_checked box19941_31_gram148_checked

def box19941_31_gram4 : Tree 12 := .split 0 0x0 3 11 (-164880669269077) box19941_31_gram5 box19941_31_gram6
private theorem box19941_31_gram4_checked : box19941_31_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram4_run box19941_31_gram4_left_eq box19941_31_gram4_right_eq box19941_31_gram5_checked box19941_31_gram6_checked

def box19941_31_gram3 : Tree 12 := .split 0 0x0 1 11 (75244292508352) box19941_31_gram4 box19941_31_gram171
private theorem box19941_31_gram3_checked : box19941_31_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram3_run box19941_31_gram3_left_eq box19941_31_gram3_right_eq box19941_31_gram4_checked box19941_31_gram171_checked

def box19941_31_gram2 : Tree 12 := .split 0 0x0 4 11 (120062480888714) box19941_31_gram3 box19941_31_gram196
private theorem box19941_31_gram2_checked : box19941_31_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram2_run box19941_31_gram2_left_eq box19941_31_gram2_right_eq box19941_31_gram3_checked box19941_31_gram196_checked

def box19941_31_gram214 : Tree 12 := .split 0 0x0 4 11 (75244292508352) box19941_31_gram215 box19941_31_gram254
private theorem box19941_31_gram214_checked : box19941_31_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram214_run box19941_31_gram214_left_eq box19941_31_gram214_right_eq box19941_31_gram215_checked box19941_31_gram254_checked

def box19941_31_gram314 : Tree 12 := .split 16 0x6532632060526571612060526520605250b165718173b073708187b381b3b731 4 11 (64039745413261) box19941_31_gram315 box19941_31_gram332
private theorem box19941_31_gram314_checked : box19941_31_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram313_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram314_run box19941_31_gram314_left_eq box19941_31_gram314_right_eq box19941_31_gram315_checked box19941_31_gram332_checked

def box19941_31_gram313 : Tree 12 := .split 0 0x0 3 11 (-108857933793625) box19941_31_gram314 box19941_31_gram345
private theorem box19941_31_gram313_checked : box19941_31_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram312_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram313_run box19941_31_gram313_left_eq box19941_31_gram313_right_eq box19941_31_gram314_checked box19941_31_gram345_checked

def box19941_31_gram348 : Tree 12 := .split 4 0xa2b5a5b4b251b731 3 11 (-108857933793625) box19941_31_gram349 box19941_31_gram356
private theorem box19941_31_gram348_checked : box19941_31_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram312_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram348_run box19941_31_gram348_left_eq box19941_31_gram348_right_eq box19941_31_gram349_checked box19941_31_gram356_checked

def box19941_31_gram312 : Tree 12 := .split 0 0x0 1 11 (86448839603442) box19941_31_gram313 box19941_31_gram348
private theorem box19941_31_gram312_checked : box19941_31_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram298_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram312_run box19941_31_gram312_left_eq box19941_31_gram312_right_eq box19941_31_gram313_checked box19941_31_gram348_checked

def box19941_31_gram298 : Tree 12 := .split 0 0x0 4 11 (52835198318171) box19941_31_gram299 box19941_31_gram312
private theorem box19941_31_gram298_checked : box19941_31_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram297_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram298_run box19941_31_gram298_left_eq box19941_31_gram298_right_eq box19941_31_gram299_checked box19941_31_gram312_checked

def box19941_31_gram297 : Tree 12 := .split 1 0xb051 3 11 (-97653386698534) box19941_31_gram298 box19941_31_gram371
private theorem box19941_31_gram297_checked : box19941_31_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram297_run box19941_31_gram297_left_eq box19941_31_gram297_right_eq box19941_31_gram298_checked box19941_31_gram371_checked

def box19941_31_gram296 : Tree 12 := .split 0 0x0 1 11 (97653386698533) box19941_31_gram297 box19941_31_gram376
private theorem box19941_31_gram296_checked : box19941_31_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram295_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram296_run box19941_31_gram296_left_eq box19941_31_gram296_right_eq box19941_31_gram297_checked box19941_31_gram376_checked

def box19941_31_gram392 : Tree 12 := .split 3 0xb652b251b051 3 11 (-97653386698534) box19941_31_gram393 box19941_31_gram418
private theorem box19941_31_gram392_checked : box19941_31_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram391_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram392_run box19941_31_gram392_left_eq box19941_31_gram392_right_eq box19941_31_gram393_checked box19941_31_gram418_checked

def box19941_31_gram429 : Tree 12 := .split 3 0x754154b1b251 3 11 (-97653386698534) box19941_31_gram430 box19941_31_gram445
private theorem box19941_31_gram429_checked : box19941_31_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram391_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram429_run box19941_31_gram429_left_eq box19941_31_gram429_right_eq box19941_31_gram430_checked box19941_31_gram445_checked

def box19941_31_gram391 : Tree 12 := .split 0 0x0 1 11 (97653386698533) box19941_31_gram392 box19941_31_gram429
private theorem box19941_31_gram391_checked : box19941_31_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram295_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram391_run box19941_31_gram391_left_eq box19941_31_gram391_right_eq box19941_31_gram392_checked box19941_31_gram429_checked

def box19941_31_gram295 : Tree 12 := .split 0 0x0 4 11 (75244292508352) box19941_31_gram296 box19941_31_gram391
private theorem box19941_31_gram295_checked : box19941_31_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram213_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram295_run box19941_31_gram295_left_eq box19941_31_gram295_right_eq box19941_31_gram296_checked box19941_31_gram391_checked

def box19941_31_gram213 : Tree 12 := .split 0 0x0 1 11 (75244292508352) box19941_31_gram214 box19941_31_gram295
private theorem box19941_31_gram213_checked : box19941_31_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram212_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram213_run box19941_31_gram213_left_eq box19941_31_gram213_right_eq box19941_31_gram214_checked box19941_31_gram295_checked

def box19941_31_gram212 : Tree 12 := .split 0 0x0 3 11 (-75244292508353) box19941_31_gram213 box19941_31_gram456
private theorem box19941_31_gram212_checked : box19941_31_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram212_run box19941_31_gram212_left_eq box19941_31_gram212_right_eq box19941_31_gram213_checked box19941_31_gram456_checked

def box19941_31_gram211 : Tree 12 := .split 0 0x0 4 11 (120062480888714) box19941_31_gram212 box19941_31_gram465
private theorem box19941_31_gram211_checked : box19941_31_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram211_run box19941_31_gram211_left_eq box19941_31_gram211_right_eq box19941_31_gram212_checked box19941_31_gram465_checked

def box19941_31_gram1 : Tree 12 := .split 25 0x6120615360328230632032102130321021532130321021536052213032102153502121303210215321303210215321303210 3 11 (-120062480888715) box19941_31_gram2 box19941_31_gram211
private theorem box19941_31_gram1_checked : box19941_31_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram1_run box19941_31_gram1_left_eq box19941_31_gram1_right_eq box19941_31_gram2_checked box19941_31_gram211_checked

def box19941_31_gram506 : Tree 12 := .split 25 0x61203210605260326571502121302153321021532130321021532130632061203210215360526032b351b251502121303210 4 11 (120062480888714) box19941_31_gram507 box19941_31_gram538
private theorem box19941_31_gram506_checked : box19941_31_gram506.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram506_run box19941_31_gram506_left_eq box19941_31_gram506_right_eq box19941_31_gram507_checked box19941_31_gram538_checked

def box19941_31_gram0 : Tree 12 := .split 19 0x2130321021533210215321303210215321303210215321303210215343713251753121303210 1 11 (120062480888714) box19941_31_gram1 box19941_31_gram506
private theorem box19941_31_gram0_checked : box19941_31_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_start = true :=
  Tree.checkToFrom_split_eq box19941_31_gram0_run box19941_31_gram0_left_eq box19941_31_gram0_right_eq box19941_31_gram1_checked box19941_31_gram506_checked

def box19941_31 : CoherenceTree 12 := .box box19941_31_gram0

theorem box19941_31_checked : box19941_31.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (209514139695972, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (209514139695972, 209698857649439)) (t := box19941_31_gram0)
    box19941_31_start_eq box19941_31_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
