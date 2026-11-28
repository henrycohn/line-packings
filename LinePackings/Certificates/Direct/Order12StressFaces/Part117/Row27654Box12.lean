module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.box27654_12_gram76

/-! # Gram checks for row 27654 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_12_gram34 : Tree 12 := .split 0 0x0 1 7 (-79848293689570) box27654_12_gram35 box27654_12_gram54
private theorem box27654_12_gram34_checked : box27654_12_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram34_run box27654_12_gram34_left_eq box27654_12_gram34_right_eq box27654_12_gram35_checked box27654_12_gram54_checked

def box27654_12_gram26 : Tree 12 := .split 0 0x0 0 7 (97961261406468) box27654_12_gram27 box27654_12_gram34
private theorem box27654_12_gram26_checked : box27654_12_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram26_run box27654_12_gram26_left_eq box27654_12_gram26_right_eq box27654_12_gram27_checked box27654_12_gram34_checked

def box27654_12_gram25 : Tree 12 := .split 0 0x0 1 7 (-62094916287866) box27654_12_gram26 box27654_12_gram75
private theorem box27654_12_gram25_checked : box27654_12_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram25_run box27654_12_gram25_left_eq box27654_12_gram25_right_eq box27654_12_gram26_checked box27654_12_gram75_checked

def box27654_12_gram23 : Tree 12 := .split 0 0x0 0 7 (77383552155673) box27654_12_gram24 box27654_12_gram25
private theorem box27654_12_gram23_checked : box27654_12_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram23_run box27654_12_gram23_left_eq box27654_12_gram23_right_eq box27654_12_gram24_checked box27654_12_gram25_checked

def box27654_12_gram1 : Tree 12 := .split 1 0x8072 1 7 (-97601671091274) box27654_12_gram2 box27654_12_gram23
private theorem box27654_12_gram1_checked : box27654_12_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram1_run box27654_12_gram1_left_eq box27654_12_gram1_right_eq box27654_12_gram2_checked box27654_12_gram23_checked

def box27654_12_gram0 : Tree 12 := .split 9 0xb5a271827082a152a0528531439098609140 0 7 (118538970657264) box27654_12_gram1 box27654_12_gram76
private theorem box27654_12_gram0_checked : box27654_12_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_start = true :=
  Tree.checkToFrom_split_eq box27654_12_gram0_run box27654_12_gram0_left_eq box27654_12_gram0_right_eq box27654_12_gram1_checked box27654_12_gram76_checked

def box27654_12 : CoherenceTree 12 := .box box27654_12_gram0

theorem box27654_12_checked : box27654_12.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27654_12_gram0)
    box27654_12_start_eq box27654_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
