module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram189
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram302
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram317
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram318
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram336
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram347
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram366
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram367
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram408
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram423
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.box19941_25_gram442

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_25_gram44 : Tree 12 := .split 2 0xb251b051 4 11 (49816930048273) box19941_25_gram45 box19941_25_gram56
private theorem box19941_25_gram44_checked : box19941_25_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram43_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram44_run box19941_25_gram44_left_eq box19941_25_gram44_right_eq box19941_25_gram45_checked box19941_25_gram56_checked

def box19941_25_gram74 : Tree 12 := .split 0 0x0 3 11 (-129203739988457) box19941_25_gram75 box19941_25_gram100
private theorem box19941_25_gram74_checked : box19941_25_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram73_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram74_run box19941_25_gram74_left_eq box19941_25_gram74_right_eq box19941_25_gram75_checked box19941_25_gram100_checked

def box19941_25_gram73 : Tree 12 := .split 0 0x0 4 11 (49816930048273) box19941_25_gram74 box19941_25_gram111
private theorem box19941_25_gram73_checked : box19941_25_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram43_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram73_run box19941_25_gram73_left_eq box19941_25_gram73_right_eq box19941_25_gram74_checked box19941_25_gram111_checked

def box19941_25_gram43 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram44 box19941_25_gram73
private theorem box19941_25_gram43_checked : box19941_25_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram43_run box19941_25_gram43_left_eq box19941_25_gram43_right_eq box19941_25_gram44_checked box19941_25_gram73_checked

def box19941_25_gram7 : Tree 12 := .split 1 0x4251 3 11 (-140544712837055) box19941_25_gram8 box19941_25_gram43
private theorem box19941_25_gram7_checked : box19941_25_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram7_run box19941_25_gram7_left_eq box19941_25_gram7_right_eq box19941_25_gram8_checked box19941_25_gram43_checked

def box19941_25_gram6 : Tree 12 := .split 0 0x0 4 11 (72498875745468) box19941_25_gram7 box19941_25_gram136
private theorem box19941_25_gram6_checked : box19941_25_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram6_run box19941_25_gram6_left_eq box19941_25_gram6_right_eq box19941_25_gram7_checked box19941_25_gram136_checked

def box19941_25_gram4 : Tree 12 := .split 0 0x0 3 11 (-163226658534250) box19941_25_gram5 box19941_25_gram6
private theorem box19941_25_gram4_checked : box19941_25_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram4_run box19941_25_gram4_left_eq box19941_25_gram4_right_eq box19941_25_gram5_checked box19941_25_gram6_checked

def box19941_25_gram163 : Tree 12 := .split 0 0x0 4 11 (72498875745468) box19941_25_gram164 box19941_25_gram189
private theorem box19941_25_gram163_checked : box19941_25_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram163_run box19941_25_gram163_left_eq box19941_25_gram163_right_eq box19941_25_gram164_checked box19941_25_gram189_checked

def box19941_25_gram3 : Tree 12 := .split 0 0x0 1 11 (72498875745468) box19941_25_gram4 box19941_25_gram163
private theorem box19941_25_gram3_checked : box19941_25_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram3_run box19941_25_gram3_left_eq box19941_25_gram3_right_eq box19941_25_gram4_checked box19941_25_gram163_checked

def box19941_25_gram2 : Tree 12 := .split 0 0x0 4 11 (117862767139859) box19941_25_gram3 box19941_25_gram198
private theorem box19941_25_gram2_checked : box19941_25_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram2_run box19941_25_gram2_left_eq box19941_25_gram2_right_eq box19941_25_gram3_checked box19941_25_gram198_checked

def box19941_25_gram288 : Tree 12 := .split 0 0x0 1 11 (83839848594065) box19941_25_gram289 box19941_25_gram302
private theorem box19941_25_gram288_checked : box19941_25_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram288_run box19941_25_gram288_left_eq box19941_25_gram288_right_eq box19941_25_gram289_checked box19941_25_gram302_checked

def box19941_25_gram274 : Tree 12 := .split 0 0x0 4 11 (49816930048273) box19941_25_gram275 box19941_25_gram288
private theorem box19941_25_gram274_checked : box19941_25_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram273_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram274_run box19941_25_gram274_left_eq box19941_25_gram274_right_eq box19941_25_gram275_checked box19941_25_gram288_checked

def box19941_25_gram273 : Tree 12 := .split 0 0x0 3 11 (-95180821442664) box19941_25_gram274 box19941_25_gram317
private theorem box19941_25_gram273_checked : box19941_25_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram273_run box19941_25_gram273_left_eq box19941_25_gram273_right_eq box19941_25_gram274_checked box19941_25_gram317_checked

def box19941_25_gram272 : Tree 12 := .split 0 0x0 1 11 (95180821442663) box19941_25_gram273 box19941_25_gram318
private theorem box19941_25_gram272_checked : box19941_25_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram272_run box19941_25_gram272_left_eq box19941_25_gram272_right_eq box19941_25_gram273_checked box19941_25_gram318_checked

def box19941_25_gram335 : Tree 12 := .split 0 0x0 1 11 (95180821442663) box19941_25_gram336 box19941_25_gram347
private theorem box19941_25_gram335_checked : box19941_25_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram271_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram335_run box19941_25_gram335_left_eq box19941_25_gram335_right_eq box19941_25_gram336_checked box19941_25_gram347_checked

def box19941_25_gram271 : Tree 12 := .split 0 0x0 4 11 (72498875745468) box19941_25_gram272 box19941_25_gram335
private theorem box19941_25_gram271_checked : box19941_25_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram271_run box19941_25_gram271_left_eq box19941_25_gram271_right_eq box19941_25_gram272_checked box19941_25_gram335_checked

def box19941_25_gram270 : Tree 12 := .split 2 0x4251b251 3 11 (-72498875745469) box19941_25_gram271 box19941_25_gram366
private theorem box19941_25_gram270_checked : box19941_25_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram214_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram270_run box19941_25_gram270_left_eq box19941_25_gram270_right_eq box19941_25_gram271_checked box19941_25_gram366_checked

def box19941_25_gram214 : Tree 12 := .split 0 0x0 1 11 (72498875745468) box19941_25_gram215 box19941_25_gram270
private theorem box19941_25_gram214_checked : box19941_25_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram214_run box19941_25_gram214_left_eq box19941_25_gram214_right_eq box19941_25_gram215_checked box19941_25_gram270_checked

def box19941_25_gram213 : Tree 12 := .split 0 0x0 4 11 (117862767139859) box19941_25_gram214 box19941_25_gram367
private theorem box19941_25_gram213_checked : box19941_25_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram213_run box19941_25_gram213_left_eq box19941_25_gram213_right_eq box19941_25_gram214_checked box19941_25_gram367_checked

def box19941_25_gram1 : Tree 12 := .split 21 0x605275326032657150218230213063206120321021536052502121303210215332102153603221303210 3 11 (-117862767139859) box19941_25_gram2 box19941_25_gram213
private theorem box19941_25_gram1_checked : box19941_25_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram1_run box19941_25_gram1_left_eq box19941_25_gram1_right_eq box19941_25_gram2_checked box19941_25_gram213_checked

def box19941_25_gram407 : Tree 12 := .split 0 0x0 3 11 (-80129160380116) box19941_25_gram408 box19941_25_gram423
private theorem box19941_25_gram407_checked : box19941_25_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram406_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram407_run box19941_25_gram407_left_eq box19941_25_gram407_right_eq box19941_25_gram408_checked box19941_25_gram423_checked

def box19941_25_gram406 : Tree 12 := .split 32 0x321072536153215321306320612042103210215360526571b251b051502121306120321021532130321061532153213032102153605275326032502121303210 4 11 (117862767139859) box19941_25_gram407 box19941_25_gram442
private theorem box19941_25_gram406_checked : box19941_25_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram406_run box19941_25_gram406_left_eq box19941_25_gram406_right_eq box19941_25_gram407_checked box19941_25_gram442_checked

def box19941_25_gram0 : Tree 12 := .split 21 0x213032102153321021532130321021532130321021532130321021532130321021534371753121303210 1 11 (117862767139859) box19941_25_gram1 box19941_25_gram406
private theorem box19941_25_gram0_checked : box19941_25_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_start = true :=
  Tree.checkToFrom_split_eq box19941_25_gram0_run box19941_25_gram0_left_eq box19941_25_gram0_right_eq box19941_25_gram1_checked box19941_25_gram406_checked

def box19941_25 : CoherenceTree 12 := .box box19941_25_gram0

theorem box19941_25_checked : box19941_25.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (208405831975173, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (208405831975173, 208590549928640)) (t := box19941_25_gram0)
    box19941_25_start_eq box19941_25_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
