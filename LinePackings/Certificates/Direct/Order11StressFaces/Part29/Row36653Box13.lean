module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram68
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram127
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram167
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram225
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram267
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram273
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram300
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram332
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram367
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram385
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram402
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram439
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram461
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram521
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram584
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram637
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.box36653_13_gram674

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_13_gram67 : Tree 11 := .split 0 0x0 5 8 (-101213395657589) box36653_13_gram68 box36653_13_gram127
private theorem box36653_13_gram67_checked : box36653_13_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram67_run box36653_13_gram67_left_eq box36653_13_gram67_right_eq box36653_13_gram68_checked box36653_13_gram127_checked

def box36653_13_gram1 : Tree 11 := .split 2 0x40515320 0 8 (101213395657588) box36653_13_gram2 box36653_13_gram67
private theorem box36653_13_gram1_checked : box36653_13_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram1_run box36653_13_gram1_left_eq box36653_13_gram1_right_eq box36653_13_gram2_checked box36653_13_gram67_checked

def box36653_13_gram272 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram273 box36653_13_gram300
private theorem box36653_13_gram272_checked : box36653_13_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram266_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram272_run box36653_13_gram272_left_eq box36653_13_gram272_right_eq box36653_13_gram273_checked box36653_13_gram300_checked

def box36653_13_gram266 : Tree 11 := .split 0 0x0 5 8 (-150724620255938) box36653_13_gram267 box36653_13_gram272
private theorem box36653_13_gram266_checked : box36653_13_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram266_run box36653_13_gram266_left_eq box36653_13_gram266_right_eq box36653_13_gram267_checked box36653_13_gram272_checked

def box36653_13_gram224 : Tree 11 := .split 0 0x0 0 8 (51702171059239) box36653_13_gram225 box36653_13_gram266
private theorem box36653_13_gram224_checked : box36653_13_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram224_run box36653_13_gram224_left_eq box36653_13_gram224_right_eq box36653_13_gram225_checked box36653_13_gram266_checked

def box36653_13_gram166 : Tree 11 := .split 0 0x0 0 5 (150724620255937) box36653_13_gram167 box36653_13_gram224
private theorem box36653_13_gram166_checked : box36653_13_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram166_run box36653_13_gram166_left_eq box36653_13_gram166_right_eq box36653_13_gram167_checked box36653_13_gram224_checked

def box36653_13_gram384 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram385 box36653_13_gram402
private theorem box36653_13_gram384_checked : box36653_13_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram366_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram384_run box36653_13_gram384_left_eq box36653_13_gram384_right_eq box36653_13_gram385_checked box36653_13_gram402_checked

def box36653_13_gram366 : Tree 11 := .split 0 0x0 0 8 (51702171059239) box36653_13_gram367 box36653_13_gram384
private theorem box36653_13_gram366_checked : box36653_13_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram365_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram366_run box36653_13_gram366_left_eq box36653_13_gram366_right_eq box36653_13_gram367_checked box36653_13_gram384_checked

def box36653_13_gram365 : Tree 11 := .split 1 0x4051 5 8 (-51702171059240) box36653_13_gram366 box36653_13_gram439
private theorem box36653_13_gram365_checked : box36653_13_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram331_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram365_run box36653_13_gram365_left_eq box36653_13_gram365_right_eq box36653_13_gram366_checked box36653_13_gram439_checked

def box36653_13_gram331 : Tree 11 := .split 0 0x0 0 5 (150724620255937) box36653_13_gram332 box36653_13_gram365
private theorem box36653_13_gram331_checked : box36653_13_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram331_run box36653_13_gram331_left_eq box36653_13_gram331_right_eq box36653_13_gram332_checked box36653_13_gram365_checked

def box36653_13_gram165 : Tree 11 := .split 0 0x0 5 8 (-101213395657589) box36653_13_gram166 box36653_13_gram331
private theorem box36653_13_gram165_checked : box36653_13_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram165_run box36653_13_gram165_left_eq box36653_13_gram165_right_eq box36653_13_gram166_checked box36653_13_gram331_checked

def box36653_13_gram583 : Tree 11 := .split 0 0x0 5 8 (-51702171059240) box36653_13_gram584 box36653_13_gram637
private theorem box36653_13_gram583_checked : box36653_13_gram583.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram582_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram583_run box36653_13_gram583_left_eq box36653_13_gram583_right_eq box36653_13_gram584_checked box36653_13_gram637_checked

def box36653_13_gram582 : Tree 11 := .split 0 0x0 0 8 (150724620255937) box36653_13_gram583 box36653_13_gram674
private theorem box36653_13_gram582_checked : box36653_13_gram582.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram520_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram582_run box36653_13_gram582_left_eq box36653_13_gram582_right_eq box36653_13_gram583_checked box36653_13_gram674_checked

def box36653_13_gram520 : Tree 11 := .split 0 0x0 0 5 (150724620255937) box36653_13_gram521 box36653_13_gram582
private theorem box36653_13_gram520_checked : box36653_13_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram460_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram520_run box36653_13_gram520_left_eq box36653_13_gram520_right_eq box36653_13_gram521_checked box36653_13_gram582_checked

def box36653_13_gram460 : Tree 11 := .split 0 0x0 5 8 (-101213395657589) box36653_13_gram461 box36653_13_gram520
private theorem box36653_13_gram460_checked : box36653_13_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram460_run box36653_13_gram460_left_eq box36653_13_gram460_right_eq box36653_13_gram461_checked box36653_13_gram520_checked

def box36653_13_gram164 : Tree 11 := .split 1 0x4051 0 8 (101213395657588) box36653_13_gram165 box36653_13_gram460
private theorem box36653_13_gram164_checked : box36653_13_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram164_run box36653_13_gram164_left_eq box36653_13_gram164_right_eq box36653_13_gram165_checked box36653_13_gram460_checked

def box36653_13_gram0 : Tree 11 := .split 3 0x603254a13260 0 5 (101213395657588) box36653_13_gram1 box36653_13_gram164
private theorem box36653_13_gram0_checked : box36653_13_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_start = true :=
  Tree.checkToFrom_split_eq box36653_13_gram0_run box36653_13_gram0_left_eq box36653_13_gram0_right_eq box36653_13_gram1_checked box36653_13_gram164_checked

def box36653_13 : CoherenceTree 11 := .box box36653_13_gram0

theorem box36653_13_checked : box36653_13.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (199805979788291, 200235844854287) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (199805979788291, 200235844854287)) (t := box36653_13_gram0)
    box36653_13_start_eq box36653_13_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
