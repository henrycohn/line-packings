module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.box30373_14_gram108

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_14_gram85 : Tree 12 := .split 6 0x958398707120705340512150 0 9 (199346841066606) box30373_14_gram86 box30373_14_gram95
private theorem box30373_14_gram85_checked : box30373_14_gram85.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram85_run box30373_14_gram85_left_eq box30373_14_gram85_right_eq box30373_14_gram86_checked box30373_14_gram95_checked

def box30373_14_gram77 : Tree 12 := .split 1 0x9130 0 5 (118253603185251) box30373_14_gram78 box30373_14_gram85
private theorem box30373_14_gram77_checked : box30373_14_gram77.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram77_run box30373_14_gram77_left_eq box30373_14_gram77_right_eq box30373_14_gram78_checked box30373_14_gram85_checked

def box30373_14_gram63 : Tree 12 := .split 1 0x2150 0 9 (189364260390706) box30373_14_gram64 box30373_14_gram77
private theorem box30373_14_gram63_checked : box30373_14_gram63.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram63_run box30373_14_gram63_left_eq box30373_14_gram63_right_eq box30373_14_gram64_checked box30373_14_gram77_checked

def box30373_14_gram62 : Tree 12 := .split 0 0x0 0 5 (133861382835939) box30373_14_gram63 box30373_14_gram108
private theorem box30373_14_gram62_checked : box30373_14_gram62.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram62_run box30373_14_gram62_left_eq box30373_14_gram62_right_eq box30373_14_gram63_checked box30373_14_gram108_checked

def box30373_14_gram48 : Tree 12 := .split 1 0x7053 0 9 (169399099038906) box30373_14_gram49 box30373_14_gram62
private theorem box30373_14_gram48_checked : box30373_14_gram48.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram48_run box30373_14_gram48_left_eq box30373_14_gram48_right_eq box30373_14_gram49_checked box30373_14_gram62_checked

def box30373_14_gram18 : Tree 12 := .split 0 0x0 0 5 (102645823534564) box30373_14_gram19 box30373_14_gram48
private theorem box30373_14_gram18_checked : box30373_14_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram18_run box30373_14_gram18_left_eq box30373_14_gram18_right_eq box30373_14_gram19_checked box30373_14_gram48_checked

def box30373_14_gram0 : Tree 12 := .split 5 0x957392736372a0726072 0 9 (129468776335306) box30373_14_gram1 box30373_14_gram18
private theorem box30373_14_gram0_checked : box30373_14_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_start = true :=
  Tree.checkToFrom_split_eq box30373_14_gram0_run box30373_14_gram0_left_eq box30373_14_gram0_right_eq box30373_14_gram1_checked box30373_14_gram18_checked

def box30373_14 : CoherenceTree 12 := .box box30373_14_gram0

theorem box30373_14_checked : box30373_14.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30373_14_gram0)
    box30373_14_start_eq box30373_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
