module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram267
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram303
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram306
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram322
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram341
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram362
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram369
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram423
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.box19941_27_gram454

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_27_gram16 : Tree 12 := .split 0 0x0 4 11 (50821322375375) box19941_27_gram17 box19941_27_gram32
private theorem box19941_27_gram16_checked : box19941_27_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram8_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram16_run box19941_27_gram16_left_eq box19941_27_gram16_right_eq box19941_27_gram17_checked box19941_27_gram32_checked

def box19941_27_gram8 : Tree 12 := .split 2 0xb251b051 3 11 (-141186272924060) box19941_27_gram9 box19941_27_gram16
private theorem box19941_27_gram8_checked : box19941_27_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram7_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram8_run box19941_27_gram8_left_eq box19941_27_gram8_right_eq box19941_27_gram9_checked box19941_27_gram16_checked

def box19941_27_gram58 : Tree 12 := .split 0 0x0 1 11 (62116941193960) box19941_27_gram59 box19941_27_gram76
private theorem box19941_27_gram58_checked : box19941_27_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram58_run box19941_27_gram58_left_eq box19941_27_gram58_right_eq box19941_27_gram59_checked box19941_27_gram76_checked

def box19941_27_gram57 : Tree 12 := .split 0 0x0 4 11 (50821322375375) box19941_27_gram58 box19941_27_gram91
private theorem box19941_27_gram57_checked : box19941_27_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram57_run box19941_27_gram57_left_eq box19941_27_gram57_right_eq box19941_27_gram58_checked box19941_27_gram91_checked

def box19941_27_gram49 : Tree 12 := .split 0 0x0 3 11 (-141186272924060) box19941_27_gram50 box19941_27_gram57
private theorem box19941_27_gram49_checked : box19941_27_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram49_run box19941_27_gram49_left_eq box19941_27_gram49_right_eq box19941_27_gram50_checked box19941_27_gram57_checked

def box19941_27_gram7 : Tree 12 := .split 0 0x0 1 11 (50821322375375) box19941_27_gram8 box19941_27_gram49
private theorem box19941_27_gram7_checked : box19941_27_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram7_run box19941_27_gram7_left_eq box19941_27_gram7_right_eq box19941_27_gram8_checked box19941_27_gram49_checked

def box19941_27_gram6 : Tree 12 := .split 0 0x0 4 11 (73412560012546) box19941_27_gram7 box19941_27_gram116
private theorem box19941_27_gram6_checked : box19941_27_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram6_run box19941_27_gram6_left_eq box19941_27_gram6_right_eq box19941_27_gram7_checked box19941_27_gram116_checked

def box19941_27_gram4 : Tree 12 := .split 0 0x0 3 11 (-163777510561231) box19941_27_gram5 box19941_27_gram6
private theorem box19941_27_gram4_checked : box19941_27_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram4_run box19941_27_gram4_left_eq box19941_27_gram4_right_eq box19941_27_gram5_checked box19941_27_gram6_checked

def box19941_27_gram141 : Tree 12 := .split 0 0x0 4 11 (73412560012546) box19941_27_gram142 box19941_27_gram167
private theorem box19941_27_gram141_checked : box19941_27_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram141_run box19941_27_gram141_left_eq box19941_27_gram141_right_eq box19941_27_gram142_checked box19941_27_gram167_checked

def box19941_27_gram3 : Tree 12 := .split 0 0x0 1 11 (73412560012546) box19941_27_gram4 box19941_27_gram141
private theorem box19941_27_gram3_checked : box19941_27_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram3_run box19941_27_gram3_left_eq box19941_27_gram3_right_eq box19941_27_gram4_checked box19941_27_gram141_checked

def box19941_27_gram2 : Tree 12 := .split 0 0x0 4 11 (118595035286888) box19941_27_gram3 box19941_27_gram178
private theorem box19941_27_gram2_checked : box19941_27_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram2_run box19941_27_gram2_left_eq box19941_27_gram2_right_eq box19941_27_gram3_checked box19941_27_gram178_checked

def box19941_27_gram266 : Tree 12 := .split 0 0x0 1 11 (84708178831131) box19941_27_gram267 box19941_27_gram284
private theorem box19941_27_gram266_checked : box19941_27_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram250_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram266_run box19941_27_gram266_left_eq box19941_27_gram266_right_eq box19941_27_gram267_checked box19941_27_gram284_checked

def box19941_27_gram250 : Tree 12 := .split 0 0x0 4 11 (50821322375375) box19941_27_gram251 box19941_27_gram266
private theorem box19941_27_gram250_checked : box19941_27_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram249_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram250_run box19941_27_gram250_left_eq box19941_27_gram250_right_eq box19941_27_gram251_checked box19941_27_gram266_checked

def box19941_27_gram249 : Tree 12 := .split 1 0xb051 3 11 (-96003797649718) box19941_27_gram250 box19941_27_gram303
private theorem box19941_27_gram249_checked : box19941_27_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram249_run box19941_27_gram249_left_eq box19941_27_gram249_right_eq box19941_27_gram250_checked box19941_27_gram303_checked

def box19941_27_gram248 : Tree 12 := .split 0 0x0 1 11 (96003797649717) box19941_27_gram249 box19941_27_gram306
private theorem box19941_27_gram248_checked : box19941_27_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram247_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram248_run box19941_27_gram248_left_eq box19941_27_gram248_right_eq box19941_27_gram249_checked box19941_27_gram306_checked

def box19941_27_gram321 : Tree 12 := .split 0 0x0 1 11 (96003797649717) box19941_27_gram322 box19941_27_gram341
private theorem box19941_27_gram321_checked : box19941_27_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram247_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram321_run box19941_27_gram321_left_eq box19941_27_gram321_right_eq box19941_27_gram322_checked box19941_27_gram341_checked

def box19941_27_gram247 : Tree 12 := .split 0 0x0 4 11 (73412560012546) box19941_27_gram248 box19941_27_gram321
private theorem box19941_27_gram247_checked : box19941_27_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram247_run box19941_27_gram247_left_eq box19941_27_gram247_right_eq box19941_27_gram248_checked box19941_27_gram321_checked

def box19941_27_gram199 : Tree 12 := .split 0 0x0 1 11 (73412560012546) box19941_27_gram200 box19941_27_gram247
private theorem box19941_27_gram199_checked : box19941_27_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram199_run box19941_27_gram199_left_eq box19941_27_gram199_right_eq box19941_27_gram200_checked box19941_27_gram247_checked

def box19941_27_gram198 : Tree 12 := .split 0 0x0 3 11 (-73412560012547) box19941_27_gram199 box19941_27_gram362
private theorem box19941_27_gram198_checked : box19941_27_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram198_run box19941_27_gram198_left_eq box19941_27_gram198_right_eq box19941_27_gram199_checked box19941_27_gram362_checked

def box19941_27_gram197 : Tree 12 := .split 0 0x0 4 11 (118595035286888) box19941_27_gram198 box19941_27_gram369
private theorem box19941_27_gram197_checked : box19941_27_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram197_run box19941_27_gram197_left_eq box19941_27_gram197_right_eq box19941_27_gram198_checked box19941_27_gram369_checked

def box19941_27_gram1 : Tree 12 := .split 24 0x657161206153605260325021823021303210215321303210215321303210215321303210215321303210215321303210 3 11 (-118595035286889) box19941_27_gram2 box19941_27_gram197
private theorem box19941_27_gram1_checked : box19941_27_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram1_run box19941_27_gram1_left_eq box19941_27_gram1_right_eq box19941_27_gram2_checked box19941_27_gram197_checked

def box19941_27_gram422 : Tree 12 := .split 22 0x6571632061207253615360526032b25150212130421032102153213032102153213032102153213032102153 4 11 (118595035286888) box19941_27_gram423 box19941_27_gram454
private theorem box19941_27_gram422_checked : box19941_27_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram422_run box19941_27_gram422_left_eq box19941_27_gram422_right_eq box19941_27_gram423_checked box19941_27_gram454_checked

def box19941_27_gram0 : Tree 12 := .split 16 0x2130321021533210215321303210215321303210215343713251753121303210 1 11 (118595035286888) box19941_27_gram1 box19941_27_gram422
private theorem box19941_27_gram0_checked : box19941_27_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_start = true :=
  Tree.checkToFrom_split_eq box19941_27_gram0_run box19941_27_gram0_left_eq box19941_27_gram0_right_eq box19941_27_gram1_checked box19941_27_gram422_checked

def box19941_27 : CoherenceTree 12 := .box box19941_27_gram0

theorem box19941_27_checked : box19941_27.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (208775267882106, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (208775267882106, 208959985835573)) (t := box19941_27_gram0)
    box19941_27_start_eq box19941_27_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
