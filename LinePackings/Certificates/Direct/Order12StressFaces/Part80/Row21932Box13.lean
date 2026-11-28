module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.box21932_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.box21932_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.box21932_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.box21932_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.box21932_13_gram72

/-! # Gram checks for row 21932 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_13_gram16 : Tree 12 := .split 6 0x703232102153321021533210 2 4 (-86676697768829) box21932_13_gram17 box21932_13_gram32
private theorem box21932_13_gram16_checked : box21932_13_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram16_run box21932_13_gram16_left_eq box21932_13_gram16_right_eq box21932_13_gram17_checked box21932_13_gram32_checked

def box21932_13_gram15 : Tree 12 := .split 0 0x0 1 2 (86924766619247) box21932_13_gram16 box21932_13_gram47
private theorem box21932_13_gram15_checked : box21932_13_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram15_run box21932_13_gram15_left_eq box21932_13_gram15_right_eq box21932_13_gram16_checked box21932_13_gram47_checked

def box21932_13_gram14 : Tree 12 := .split 0 0x0 2 4 (-67011895879995) box21932_13_gram15 box21932_13_gram72
private theorem box21932_13_gram14_checked : box21932_13_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram14_run box21932_13_gram14_left_eq box21932_13_gram14_right_eq box21932_13_gram15_checked box21932_13_gram72_checked

def box21932_13_gram0 : Tree 12 := .split 2 0x43718531 2 4 (-106341499657662) box21932_13_gram1 box21932_13_gram14
private theorem box21932_13_gram0_checked : box21932_13_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_start = true :=
  Tree.checkToFrom_split_eq box21932_13_gram0_run box21932_13_gram0_left_eq box21932_13_gram0_right_eq box21932_13_gram1_checked box21932_13_gram14_checked

def box21932_13 : CoherenceTree 12 := .box box21932_13_gram0

theorem box21932_13_checked : box21932_13.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21932_13_gram0)
    box21932_13_start_eq box21932_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
