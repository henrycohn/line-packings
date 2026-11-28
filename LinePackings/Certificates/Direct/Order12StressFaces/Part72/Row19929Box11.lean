module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.box19929_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.box19929_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11.box19929_11_gram24

/-! # Gram checks for row 19929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19929_11_gram1 : Tree 12 := .split 53 0xa387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a873a387a8b3a87321303210a387a8b3a873b253215321303210a387a8b3a873215321303210a387a8b3215321303210a387a873215361526032502121303210a387a8b3a873215365b263b22130 0 7 (133024467027376) box19929_11_gram2 box19929_11_gram3
private theorem box19929_11_gram1_checked : box19929_11_gram1.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box19929_11_gram1_run box19929_11_gram1_left_eq box19929_11_gram1_right_eq box19929_11_gram2_checked box19929_11_gram3_checked

def box19929_11_gram0 : Tree 12 := .split 32 0xb253a532321086b9a387b986a8b3a2b3a873b25321532130321086b9a387b986a8b3a87321532130321086b963b8a387b265a8b3b08321533251753121303210 0 10 (-65054385870260) box19929_11_gram1 box19929_11_gram24
private theorem box19929_11_gram0_checked : box19929_11_gram0.checkToFrom row19929Orientation.signs (fun _ => false) box19929_11_start = true :=
  Tree.checkToFrom_split_eq box19929_11_gram0_run box19929_11_gram0_left_eq box19929_11_gram0_right_eq box19929_11_gram1_checked box19929_11_gram24_checked

def box19929_11 : CoherenceTree 12 := .box box19929_11_gram0

theorem box19929_11_checked : box19929_11.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19929Pattern) (s := row19929Orientation.signs) (cuts := row19929Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19929_11_gram0)
    box19929_11_start_eq box19929_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
