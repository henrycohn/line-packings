module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.box30243_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.box30243_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.box30243_14_gram34

/-! # Gram checks for row 30243 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30243_14_gram1 : Tree 12 := .split 0 0x0 3 4 (5021993654726) box30243_14_gram2 box30243_14_gram9
private theorem box30243_14_gram1_checked : box30243_14_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram1_run box30243_14_gram1_left_eq box30243_14_gram1_right_eq box30243_14_gram2_checked box30243_14_gram9_checked

def box30243_14_gram0 : Tree 12 := .split 5 0x31806153805360534381 3 4 (73124469683986) box30243_14_gram1 box30243_14_gram34
private theorem box30243_14_gram0_checked : box30243_14_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_start = true :=
  Tree.checkToFrom_split_eq box30243_14_gram0_run box30243_14_gram0_left_eq box30243_14_gram0_right_eq box30243_14_gram1_checked box30243_14_gram34_checked

def box30243_14 : CoherenceTree 12 := .box box30243_14_gram0

theorem box30243_14_checked : box30243_14.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30243_14_gram0)
    box30243_14_start_eq box30243_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
