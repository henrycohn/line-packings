module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.box21109_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.box21109_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.box21109_9_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.box21109_9_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09.box21109_9_gram34

/-! # Gram checks for row 21109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21109_9_gram3 : Tree 12 := .split 19 0x80438453a432541073852153532150213210215353213210a253215342315321321021535321 0 7 (175817194443742) box21109_9_gram4 box21109_9_gram15
private theorem box21109_9_gram3_checked : box21109_9_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box21109_9_gram3_run box21109_9_gram3_left_eq box21109_9_gram3_right_eq box21109_9_gram4_checked box21109_9_gram15_checked

def box21109_9_gram28 : Tree 12 := .split 11 0xa4326540213054103210532150212130321021303210 0 7 (175817194443742) box21109_9_gram29 box21109_9_gram34
private theorem box21109_9_gram28_checked : box21109_9_gram28.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram28_run box21109_9_gram28_left_eq box21109_9_gram28_right_eq box21109_9_gram29_checked box21109_9_gram34_checked

def box21109_9_gram2 : Tree 12 := .split 0 0x0 1 2 (85844007672361) box21109_9_gram3 box21109_9_gram28
private theorem box21109_9_gram2_checked : box21109_9_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21109_9_gram2_run box21109_9_gram2_left_eq box21109_9_gram2_right_eq box21109_9_gram3_checked box21109_9_gram28_checked

def box21109_9_gram0 : Tree 12 := .split 31 0x8043548121303210845321535481213032108453215354812130541032102153543250212130321021532130748598758475904342603260634061406310 0 7 (143043838958844) box21109_9_gram1 box21109_9_gram2
private theorem box21109_9_gram0_checked : box21109_9_gram0.checkToFrom row21109Orientation.signs (fun _ => false) box21109_9_start = true :=
  Tree.checkToFrom_split_eq box21109_9_gram0_run box21109_9_gram0_left_eq box21109_9_gram0_right_eq box21109_9_gram1_checked box21109_9_gram2_checked

def box21109_9 : CoherenceTree 12 := .box box21109_9_gram0

theorem box21109_9_checked : box21109_9.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21109Pattern) (s := row21109Orientation.signs) (cuts := row21109Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21109_9_gram0)
    box21109_9_start_eq box21109_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
