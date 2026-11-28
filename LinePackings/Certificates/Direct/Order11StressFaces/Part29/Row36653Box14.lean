module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram70
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram137
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram183
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram245
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram291
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram297
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram324
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram354
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram392
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram421
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram440
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram479
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram500
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram547
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram562
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram603
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram633
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram658
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram677
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.box36653_14_gram714

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_14_gram69 : Tree 11 := .split 0 0x0 5 8 (-102039267064658) box36653_14_gram70 box36653_14_gram137
private theorem box36653_14_gram69_checked : box36653_14_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram69_run box36653_14_gram69_left_eq box36653_14_gram69_right_eq box36653_14_gram70_checked box36653_14_gram137_checked

def box36653_14_gram1 : Tree 11 := .split 2 0x40515320 0 8 (102039267064658) box36653_14_gram2 box36653_14_gram69
private theorem box36653_14_gram1_checked : box36653_14_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram1_run box36653_14_gram1_left_eq box36653_14_gram1_right_eq box36653_14_gram2_checked box36653_14_gram69_checked

def box36653_14_gram296 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram297 box36653_14_gram324
private theorem box36653_14_gram296_checked : box36653_14_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram290_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram296_run box36653_14_gram296_left_eq box36653_14_gram296_right_eq box36653_14_gram297_checked box36653_14_gram324_checked

def box36653_14_gram290 : Tree 11 := .split 0 0x0 5 8 (-151352488492470) box36653_14_gram291 box36653_14_gram296
private theorem box36653_14_gram290_checked : box36653_14_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram290_run box36653_14_gram290_left_eq box36653_14_gram290_right_eq box36653_14_gram291_checked box36653_14_gram296_checked

def box36653_14_gram244 : Tree 11 := .split 0 0x0 0 8 (52726045636846) box36653_14_gram245 box36653_14_gram290
private theorem box36653_14_gram244_checked : box36653_14_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram182_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram244_run box36653_14_gram244_left_eq box36653_14_gram244_right_eq box36653_14_gram245_checked box36653_14_gram290_checked

def box36653_14_gram182 : Tree 11 := .split 0 0x0 0 5 (151352488492470) box36653_14_gram183 box36653_14_gram244
private theorem box36653_14_gram182_checked : box36653_14_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram181_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram182_run box36653_14_gram182_left_eq box36653_14_gram182_right_eq box36653_14_gram183_checked box36653_14_gram244_checked

def box36653_14_gram420 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram421 box36653_14_gram440
private theorem box36653_14_gram420_checked : box36653_14_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram419_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram420_run box36653_14_gram420_left_eq box36653_14_gram420_right_eq box36653_14_gram421_checked box36653_14_gram440_checked

def box36653_14_gram419 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram420 box36653_14_gram479
private theorem box36653_14_gram419_checked : box36653_14_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram391_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram419_run box36653_14_gram419_left_eq box36653_14_gram419_right_eq box36653_14_gram420_checked box36653_14_gram479_checked

def box36653_14_gram391 : Tree 11 := .split 1 0x4051 0 8 (52726045636846) box36653_14_gram392 box36653_14_gram419
private theorem box36653_14_gram391_checked : box36653_14_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram353_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram391_run box36653_14_gram391_left_eq box36653_14_gram391_right_eq box36653_14_gram392_checked box36653_14_gram419_checked

def box36653_14_gram353 : Tree 11 := .split 0 0x0 0 5 (151352488492470) box36653_14_gram354 box36653_14_gram391
private theorem box36653_14_gram353_checked : box36653_14_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram181_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram353_run box36653_14_gram353_left_eq box36653_14_gram353_right_eq box36653_14_gram354_checked box36653_14_gram391_checked

def box36653_14_gram181 : Tree 11 := .split 0 0x0 5 8 (-102039267064658) box36653_14_gram182 box36653_14_gram353
private theorem box36653_14_gram181_checked : box36653_14_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram180_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram181_run box36653_14_gram181_left_eq box36653_14_gram181_right_eq box36653_14_gram182_checked box36653_14_gram353_checked

def box36653_14_gram499 : Tree 11 := .split 0 0x0 0 5 (151352488492470) box36653_14_gram500 box36653_14_gram547
private theorem box36653_14_gram499_checked : box36653_14_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram498_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram499_run box36653_14_gram499_left_eq box36653_14_gram499_right_eq box36653_14_gram500_checked box36653_14_gram547_checked

def box36653_14_gram561 : Tree 11 := .split 1 0x5320 0 8 (151352488492470) box36653_14_gram562 box36653_14_gram603
private theorem box36653_14_gram561_checked : box36653_14_gram561.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram560_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram561_run box36653_14_gram561_left_eq box36653_14_gram561_right_eq box36653_14_gram562_checked box36653_14_gram603_checked

def box36653_14_gram632 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram633 box36653_14_gram658
private theorem box36653_14_gram632_checked : box36653_14_gram632.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram631_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram632_run box36653_14_gram632_left_eq box36653_14_gram632_right_eq box36653_14_gram633_checked box36653_14_gram658_checked

def box36653_14_gram631 : Tree 11 := .split 0 0x0 5 8 (-52726045636846) box36653_14_gram632 box36653_14_gram677
private theorem box36653_14_gram631_checked : box36653_14_gram631.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram630_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram631_run box36653_14_gram631_left_eq box36653_14_gram631_right_eq box36653_14_gram632_checked box36653_14_gram677_checked

def box36653_14_gram630 : Tree 11 := .split 1 0x4051 0 8 (151352488492470) box36653_14_gram631 box36653_14_gram714
private theorem box36653_14_gram630_checked : box36653_14_gram630.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram560_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram630_run box36653_14_gram630_left_eq box36653_14_gram630_right_eq box36653_14_gram631_checked box36653_14_gram714_checked

def box36653_14_gram560 : Tree 11 := .split 0 0x0 0 5 (151352488492470) box36653_14_gram561 box36653_14_gram630
private theorem box36653_14_gram560_checked : box36653_14_gram560.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram498_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram560_run box36653_14_gram560_left_eq box36653_14_gram560_right_eq box36653_14_gram561_checked box36653_14_gram630_checked

def box36653_14_gram498 : Tree 11 := .split 0 0x0 5 8 (-102039267064658) box36653_14_gram499 box36653_14_gram560
private theorem box36653_14_gram498_checked : box36653_14_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram180_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram498_run box36653_14_gram498_left_eq box36653_14_gram498_right_eq box36653_14_gram499_checked box36653_14_gram560_checked

def box36653_14_gram180 : Tree 11 := .split 1 0x4051 0 8 (102039267064658) box36653_14_gram181 box36653_14_gram498
private theorem box36653_14_gram180_checked : box36653_14_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram180_run box36653_14_gram180_left_eq box36653_14_gram180_right_eq box36653_14_gram181_checked box36653_14_gram498_checked

def box36653_14_gram0 : Tree 11 := .split 3 0x3260603254a1 0 5 (102039267064658) box36653_14_gram1 box36653_14_gram180
private theorem box36653_14_gram0_checked : box36653_14_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_start = true :=
  Tree.checkToFrom_split_eq box36653_14_gram0_run box36653_14_gram0_left_eq box36653_14_gram0_right_eq box36653_14_gram1_checked box36653_14_gram180_checked

def box36653_14 : CoherenceTree 11 := .box box36653_14_gram0

theorem box36653_14_checked : box36653_14.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (200235844854287, 200665709920282) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (200235844854287, 200665709920282)) (t := box36653_14_gram0)
    box36653_14_start_eq box36653_14_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
