module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.box27919_7_gram140

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_7_gram92 : Tree 12 := .split 3 0x985385415471 3 7 (90745389818228) box27919_7_gram93 box27919_7_gram118
private theorem box27919_7_gram92_checked : box27919_7_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram92_run box27919_7_gram92_left_eq box27919_7_gram92_right_eq box27919_7_gram93_checked box27919_7_gram118_checked

def box27919_7_gram76 : Tree 12 := .split 0 0x0 1 7 (-90745389818229) box27919_7_gram77 box27919_7_gram92
private theorem box27919_7_gram76_checked : box27919_7_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram76_run box27919_7_gram76_left_eq box27919_7_gram76_right_eq box27919_7_gram77_checked box27919_7_gram92_checked

def box27919_7_gram26 : Tree 12 := .split 1 0x8271 3 7 (67545793703079) box27919_7_gram27 box27919_7_gram76
private theorem box27919_7_gram26_checked : box27919_7_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram26_run box27919_7_gram26_left_eq box27919_7_gram26_right_eq box27919_7_gram27_checked box27919_7_gram76_checked

def box27919_7_gram25 : Tree 12 := .split 0 0x0 1 7 (-67545793703079) box27919_7_gram26 box27919_7_gram129
private theorem box27919_7_gram25_checked : box27919_7_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram25_run box27919_7_gram25_left_eq box27919_7_gram25_right_eq box27919_7_gram26_checked box27919_7_gram129_checked

def box27919_7_gram24 : Tree 12 := .split 0 0x0 3 7 (113944985933378) box27919_7_gram25 box27919_7_gram140
private theorem box27919_7_gram24_checked : box27919_7_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram24_run box27919_7_gram24_left_eq box27919_7_gram24_right_eq box27919_7_gram25_checked box27919_7_gram140_checked

def box27919_7_gram0 : Tree 12 := .split 3 0x92b5b1526152 1 7 (-113944985933378) box27919_7_gram1 box27919_7_gram24
private theorem box27919_7_gram0_checked : box27919_7_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_start = true :=
  Tree.checkToFrom_split_eq box27919_7_gram0_run box27919_7_gram0_left_eq box27919_7_gram0_right_eq box27919_7_gram1_checked box27919_7_gram24_checked

def box27919_7 : CoherenceTree 12 := .box box27919_7_gram0

theorem box27919_7_checked : box27919_7.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27919_7_gram0)
    box27919_7_start_eq box27919_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
