module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram152
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.box27919_11_gram162

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_11_gram22 : Tree 12 := .split 2 0x43759783 1 7 (-92663385251509) box27919_11_gram23 box27919_11_gram30
private theorem box27919_11_gram22_checked : box27919_11_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram22_run box27919_11_gram22_left_eq box27919_11_gram22_right_eq box27919_11_gram23_checked box27919_11_gram30_checked

def box27919_11_gram53 : Tree 12 := .split 1 0x9783 1 7 (-92663385251509) box27919_11_gram54 box27919_11_gram77
private theorem box27919_11_gram53_checked : box27919_11_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram53_run box27919_11_gram53_left_eq box27919_11_gram53_right_eq box27919_11_gram54_checked box27919_11_gram77_checked

def box27919_11_gram21 : Tree 12 := .split 1 0x5471 3 7 (48299449111477) box27919_11_gram22 box27919_11_gram53
private theorem box27919_11_gram21_checked : box27919_11_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram21_run box27919_11_gram21_left_eq box27919_11_gram21_right_eq box27919_11_gram22_checked box27919_11_gram53_checked

def box27919_11_gram20 : Tree 12 := .split 0 0x0 1 7 (-70274246969372) box27919_11_gram21 box27919_11_gram108
private theorem box27919_11_gram20_checked : box27919_11_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram20_run box27919_11_gram20_left_eq box27919_11_gram20_right_eq box27919_11_gram21_checked box27919_11_gram108_checked

def box27919_11_gram111 : Tree 12 := .split 0 0x0 1 7 (-92663385251509) box27919_11_gram112 box27919_11_gram125
private theorem box27919_11_gram111_checked : box27919_11_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram110_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram111_run box27919_11_gram111_left_eq box27919_11_gram111_right_eq box27919_11_gram112_checked box27919_11_gram125_checked

def box27919_11_gram110 : Tree 12 := .split 1 0x8271 3 7 (93906406524235) box27919_11_gram111 box27919_11_gram152
private theorem box27919_11_gram110_checked : box27919_11_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram109_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram110_run box27919_11_gram110_left_eq box27919_11_gram110_right_eq box27919_11_gram111_checked box27919_11_gram152_checked

def box27919_11_gram109 : Tree 12 := .split 0 0x0 1 7 (-70274246969372) box27919_11_gram110 box27919_11_gram161
private theorem box27919_11_gram109_checked : box27919_11_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram109_run box27919_11_gram109_left_eq box27919_11_gram109_right_eq box27919_11_gram110_checked box27919_11_gram161_checked

def box27919_11_gram19 : Tree 12 := .split 0 0x0 3 7 (71102927817856) box27919_11_gram20 box27919_11_gram109
private theorem box27919_11_gram19_checked : box27919_11_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram19_run box27919_11_gram19_left_eq box27919_11_gram19_right_eq box27919_11_gram20_checked box27919_11_gram109_checked

def box27919_11_gram1 : Tree 12 := .split 0 0x0 1 7 (-115052523533645) box27919_11_gram2 box27919_11_gram19
private theorem box27919_11_gram1_checked : box27919_11_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram1_run box27919_11_gram1_left_eq box27919_11_gram1_right_eq box27919_11_gram2_checked box27919_11_gram19_checked

def box27919_11_gram0 : Tree 12 := .split 3 0xb48192b5b152 3 7 (116709885230614) box27919_11_gram1 box27919_11_gram162
private theorem box27919_11_gram0_checked : box27919_11_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_start = true :=
  Tree.checkToFrom_split_eq box27919_11_gram0_run box27919_11_gram0_left_eq box27919_11_gram0_right_eq box27919_11_gram1_checked box27919_11_gram162_checked

def box27919_11 : CoherenceTree 12 := .box box27919_11_gram0

theorem box27919_11_checked : box27919_11.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27919_11_gram0)
    box27919_11_start_eq box27919_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
