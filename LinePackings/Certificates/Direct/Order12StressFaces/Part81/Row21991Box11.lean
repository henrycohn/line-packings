module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box11.box21991_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box11.box21991_11_gram4

/-! # Gram checks for row 21991 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21991_11_gram0 : Tree 12 := .split 24 0x215321303210215321303210215380515021213032107385718521532130321097ba85b7a58721533251946021303210 0 7 (134566209802713) box21991_11_gram1 box21991_11_gram4
private theorem box21991_11_gram0_checked : box21991_11_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_start = true :=
  Tree.checkToFrom_split_eq box21991_11_gram0_run box21991_11_gram0_left_eq box21991_11_gram0_right_eq box21991_11_gram1_checked box21991_11_gram4_checked

def box21991_11 : CoherenceTree 12 := .box box21991_11_gram0

theorem box21991_11_checked : box21991_11.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21991_11_gram0)
    box21991_11_start_eq box21991_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
