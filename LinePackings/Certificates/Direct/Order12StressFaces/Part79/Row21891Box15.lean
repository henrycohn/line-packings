module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.box21891_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.box21891_15_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.box21891_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.box21891_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.box21891_15_gram48

/-! # Gram checks for row 21891 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_15_gram12 : Tree 12 := .split 5 0x7032a341502143723251 2 4 (-86816903154739) box21891_15_gram13 box21891_15_gram26
private theorem box21891_15_gram12_checked : box21891_15_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram12_run box21891_15_gram12_left_eq box21891_15_gram12_right_eq box21891_15_gram13_checked box21891_15_gram26_checked

def box21891_15_gram11 : Tree 12 := .split 0 0x0 1 2 (88626795755490) box21891_15_gram12 box21891_15_gram35
private theorem box21891_15_gram11_checked : box21891_15_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram11_run box21891_15_gram11_left_eq box21891_15_gram11_right_eq box21891_15_gram12_checked box21891_15_gram35_checked

def box21891_15_gram10 : Tree 12 := .split 0 0x0 2 4 (-67836726087693) box21891_15_gram11 box21891_15_gram48
private theorem box21891_15_gram10_checked : box21891_15_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram10_run box21891_15_gram10_left_eq box21891_15_gram10_right_eq box21891_15_gram11_checked box21891_15_gram48_checked

def box21891_15_gram0 : Tree 12 := .split 4 0x9562537143718531 2 4 (-105797080221784) box21891_15_gram1 box21891_15_gram10
private theorem box21891_15_gram0_checked : box21891_15_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_start = true :=
  Tree.checkToFrom_split_eq box21891_15_gram0_run box21891_15_gram0_left_eq box21891_15_gram0_right_eq box21891_15_gram1_checked box21891_15_gram10_checked

def box21891_15 : CoherenceTree 12 := .box box21891_15_gram0

theorem box21891_15_checked : box21891_15.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21891_15_gram0)
    box21891_15_start_eq box21891_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
