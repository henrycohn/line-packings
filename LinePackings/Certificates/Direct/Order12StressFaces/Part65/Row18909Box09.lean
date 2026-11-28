module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram164
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram235
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram296
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.box18909_9_gram314

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_9_gram21 : Tree 12 := .split 4 0x5391435161945491 3 9 (-65384351566683) box18909_9_gram22 box18909_9_gram27
private theorem box18909_9_gram21_checked : box18909_9_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram21_run box18909_9_gram21_left_eq box18909_9_gram21_right_eq box18909_9_gram22_checked box18909_9_gram27_checked

def box18909_9_gram20 : Tree 12 := .split 4 0x9153906293759253 1 9 (66117470103592) box18909_9_gram21 box18909_9_gram48
private theorem box18909_9_gram20_checked : box18909_9_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram20_run box18909_9_gram20_left_eq box18909_9_gram20_right_eq box18909_9_gram21_checked box18909_9_gram48_checked

def box18909_9_gram50 : Tree 12 := .split 1 0x9051 3 9 (-61691102485133) box18909_9_gram51 box18909_9_gram90
private theorem box18909_9_gram50_checked : box18909_9_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram50_run box18909_9_gram50_left_eq box18909_9_gram50_right_eq box18909_9_gram51_checked box18909_9_gram90_checked

def box18909_9_gram49 : Tree 12 := .split 0 0x0 1 9 (83436564772828) box18909_9_gram50 box18909_9_gram117
private theorem box18909_9_gram49_checked : box18909_9_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram49_run box18909_9_gram49_left_eq box18909_9_gram49_right_eq box18909_9_gram50_checked box18909_9_gram117_checked

def box18909_9_gram19 : Tree 12 := .split 0 0x0 5 9 (-4096939428485) box18909_9_gram20 box18909_9_gram49
private theorem box18909_9_gram19_checked : box18909_9_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram19_run box18909_9_gram19_left_eq box18909_9_gram19_right_eq box18909_9_gram20_checked box18909_9_gram49_checked

def box18909_9_gram1 : Tree 12 := .split 21 0x823021303210215360525021213032107253215321303210215321303210215321303210215321303210 3 9 (-100064798108351) box18909_9_gram2 box18909_9_gram19
private theorem box18909_9_gram1_checked : box18909_9_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram1_run box18909_9_gram1_left_eq box18909_9_gram1_right_eq box18909_9_gram2_checked box18909_9_gram19_checked

def box18909_9_gram163 : Tree 12 := .split 1 0x6397 5 9 (96981885010838) box18909_9_gram164 box18909_9_gram187
private theorem box18909_9_gram163_checked : box18909_9_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram162_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram163_run box18909_9_gram163_left_eq box18909_9_gram163_right_eq box18909_9_gram164_checked box18909_9_gram187_checked

def box18909_9_gram162 : Tree 12 := .split 1 0x6194 3 9 (-69358615698396) box18909_9_gram163 box18909_9_gram200
private theorem box18909_9_gram162_checked : box18909_9_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram161_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram162_run box18909_9_gram162_left_eq box18909_9_gram162_right_eq box18909_9_gram163_checked box18909_9_gram200_checked

def box18909_9_gram215 : Tree 12 := .split 4 0x917474919174a971 3 9 (-69358615698396) box18909_9_gram216 box18909_9_gram235
private theorem box18909_9_gram215_checked : box18909_9_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram161_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram215_run box18909_9_gram215_left_eq box18909_9_gram215_right_eq box18909_9_gram216_checked box18909_9_gram235_checked

def box18909_9_gram161 : Tree 12 := .split 0 0x0 1 9 (83436564772828) box18909_9_gram162 box18909_9_gram215
private theorem box18909_9_gram161_checked : box18909_9_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram160_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram161_run box18909_9_gram161_left_eq box18909_9_gram161_right_eq box18909_9_gram162_checked box18909_9_gram215_checked

def box18909_9_gram295 : Tree 12 := .split 1 0x9051 1 9 (111150878002374) box18909_9_gram296 box18909_9_gram303
private theorem box18909_9_gram295_checked : box18909_9_gram295.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram294_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram295_run box18909_9_gram295_left_eq box18909_9_gram295_right_eq box18909_9_gram296_checked box18909_9_gram303_checked

def box18909_9_gram294 : Tree 12 := .split 1 0x9532 5 9 (162098323754940) box18909_9_gram295 box18909_9_gram314
private theorem box18909_9_gram294_checked : box18909_9_gram294.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram280_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram294_run box18909_9_gram294_left_eq box18909_9_gram294_right_eq box18909_9_gram295_checked box18909_9_gram314_checked

def box18909_9_gram280 : Tree 12 := .split 5 0x91747491917474919174 3 9 (-69358615698396) box18909_9_gram281 box18909_9_gram294
private theorem box18909_9_gram280_checked : box18909_9_gram280.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram272_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram280_run box18909_9_gram280_left_eq box18909_9_gram280_right_eq box18909_9_gram281_checked box18909_9_gram294_checked

def box18909_9_gram272 : Tree 12 := .split 0 0x0 1 9 (83436564772828) box18909_9_gram273 box18909_9_gram280
private theorem box18909_9_gram272_checked : box18909_9_gram272.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram160_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram272_run box18909_9_gram272_left_eq box18909_9_gram272_right_eq box18909_9_gram273_checked box18909_9_gram280_checked

def box18909_9_gram160 : Tree 12 := .split 0 0x0 5 9 (130908283497181) box18909_9_gram161 box18909_9_gram272
private theorem box18909_9_gram160_checked : box18909_9_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram130_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram160_run box18909_9_gram160_left_eq box18909_9_gram160_right_eq box18909_9_gram161_checked box18909_9_gram272_checked

def box18909_9_gram130 : Tree 12 := .split 21 0x605250218230213032102153213042103210215321303210215321303210215321303210215321303210 3 9 (-115399824534878) box18909_9_gram131 box18909_9_gram160
private theorem box18909_9_gram130_checked : box18909_9_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram130_run box18909_9_gram130_left_eq box18909_9_gram130_right_eq box18909_9_gram131_checked box18909_9_gram160_checked

def box18909_9_gram0 : Tree 12 := .split 17 0x215321303210215321303210215332102153a9719571a47132514380814021303210 5 9 (63055486524495) box18909_9_gram1 box18909_9_gram130
private theorem box18909_9_gram0_checked : box18909_9_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_start = true :=
  Tree.checkToFrom_split_eq box18909_9_gram0_run box18909_9_gram0_left_eq box18909_9_gram0_right_eq box18909_9_gram1_checked box18909_9_gram130_checked

def box18909_9 : CoherenceTree 12 := .box box18909_9_gram0

theorem box18909_9_checked : box18909_9.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18909_9_gram0)
    box18909_9_start_eq box18909_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
