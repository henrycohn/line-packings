module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.box27654_14_gram90

/-! # Gram checks for row 27654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_14_gram36 : Tree 12 := .split 0 0x0 1 7 (-79522313674161) box27654_14_gram37 box27654_14_gram62
private theorem box27654_14_gram36_checked : box27654_14_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram36_run box27654_14_gram36_left_eq box27654_14_gram36_right_eq box27654_14_gram37_checked box27654_14_gram62_checked

def box27654_14_gram24 : Tree 12 := .split 0 0x0 0 7 (100355826466958) box27654_14_gram25 box27654_14_gram36
private theorem box27654_14_gram24_checked : box27654_14_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram24_run box27654_14_gram24_left_eq box27654_14_gram24_right_eq box27654_14_gram25_checked box27654_14_gram36_checked

def box27654_14_gram23 : Tree 12 := .split 0 0x0 1 7 (-62607663202344) box27654_14_gram24 box27654_14_gram89
private theorem box27654_14_gram23_checked : box27654_14_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram23_run box27654_14_gram23_left_eq box27654_14_gram23_right_eq box27654_14_gram24_checked box27654_14_gram89_checked

def box27654_14_gram21 : Tree 12 := .split 1 0xb174 0 7 (80626329839070) box27654_14_gram22 box27654_14_gram23
private theorem box27654_14_gram21_checked : box27654_14_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram21_run box27654_14_gram21_left_eq box27654_14_gram21_right_eq box27654_14_gram22_checked box27654_14_gram23_checked

def box27654_14_gram1 : Tree 12 := .split 1 0x8072 1 7 (-96436964145977) box27654_14_gram2 box27654_14_gram21
private theorem box27654_14_gram1_checked : box27654_14_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram1_run box27654_14_gram1_left_eq box27654_14_gram1_right_eq box27654_14_gram2_checked box27654_14_gram21_checked

def box27654_14_gram0 : Tree 12 := .split 7 0xb5a27182a152a052853198609140 0 7 (120085323094847) box27654_14_gram1 box27654_14_gram90
private theorem box27654_14_gram0_checked : box27654_14_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_start = true :=
  Tree.checkToFrom_split_eq box27654_14_gram0_run box27654_14_gram0_left_eq box27654_14_gram0_right_eq box27654_14_gram1_checked box27654_14_gram90_checked

def box27654_14 : CoherenceTree 12 := .box box27654_14_gram0

theorem box27654_14_checked : box27654_14.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27654_14_gram0)
    box27654_14_start_eq box27654_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
