module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_9_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (198086519524310, 198516384590305))

private def box35053_9_grid1 :=
  splitChild? row35053Orientation.signs box35053_9_start 5 0x54a13210615391402130 3 10 (-100958073903364) false

private def box35053_9_grid2 :=
  splitChild? row35053Orientation.signs box35053_9_grid1 0 0x0 1 10 (71894132244905) false

def box35053_9_gram2 : Tree 11 := .split 2 0x718484a7 3 10 (-149737229246835) (.split 3 0xa083809398a3 1 10 (34611913547721) (.close 20 0xa064607264907653607275a4765375a1a78173a875a471a470a4a78171a4a78171a454a1a781a031) (.close 42 0x76307620738575637653607275627062762073a875a470a4765360727062a78175a471a470a47653a78173a875a471a4a78171a4a781a49060947184a054645384a154a1a490a083a051805150a485a154a1a031)) (.split 1 0xa083 1 10 (34611913547721) (.close 18 0x706276a170a1a78171a46194609464a391a39143a04343a1a78143a871a484a1a781a051) (.close 34 0x706276a1a781a6716150762071a470a46072a78171a470a450a46094a78171a4a781a49071a4a054a781a4907184a054645384a154a1a490a083a0518051504185a154a1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_9_gram2_checked : box35053_9_gram2.checkToFrom row35053Orientation.signs (fun _ => false) box35053_9_grid2 = true := by
  decide +kernel

private def box35053_9_grid3 :=
  splitChild? row35053Orientation.signs box35053_9_grid1 0 0x0 1 10 (71894132244905) true

def box35053_9_gram3 : Tree 11 := .split 6 0xa05150a454a1a051a185a041 3 10 (-145343826797937) (.close 1 0xa031) (.split 36 0xa18585a480a4a054a08354a1a49080a4a054a08384a154a1a49080a4a05454a1a49050a4a054a08354a1a490a18585a480a4a05484a154a1a490a083a18585a480a484a1a49098a3 1 10 (107926605682593) (.close 89 0x87627632768182613261862132a02130321063a973a8a28761a53265a754a054a6838653753254a140a152818621a4902130531061a573853285326585a475a450a4a784a0545263865354a1a6915281a2518251a49021509140752053105210321073a885a470a450a4a784a0549083526361537062213032103265a49021505310521050a46094a05480a39083645354a1a7818651a490531050a47184a05480a3a08385a184a154a180a150a1a051a490) (.close 29 0x90729762706276329261603191a03250215076205310521061a570a450a46094a7847354a054645384a154a143a150a140a1a691a451a051a041))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_9_gram3_checked : box35053_9_gram3.checkToFrom row35053Orientation.signs (fun _ => false) box35053_9_grid3 = true := by
  decide +kernel

def box35053_9_gram1 : Tree 11 := .split 0 0x0 1 10 (71894132244905) box35053_9_gram2 box35053_9_gram3

private theorem box35053_9_gram1_checked : box35053_9_gram1.checkToFrom row35053Orientation.signs (fun _ => false) box35053_9_grid1 = true :=
  Tree.checkToFrom_split_of box35053_9_gram2_checked box35053_9_gram3_checked

private def box35053_9_grid4 :=
  splitChild? row35053Orientation.signs box35053_9_start 5 0x54a13210615391402130 3 10 (-100958073903364) true

def box35053_9_gram4 : Tree 11 := .close 9 0x439664a563a543a5a465a65464a354a3a653

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_9_gram4_checked : box35053_9_gram4.checkToFrom row35053Orientation.signs (fun _ => false) box35053_9_grid4 = true := by
  decide +kernel

def box35053_9_gram0 : Tree 11 := .split 5 0x54a13210615391402130 3 10 (-100958073903364) box35053_9_gram1 box35053_9_gram4

private theorem box35053_9_gram0_checked : box35053_9_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_9_start = true :=
  Tree.checkToFrom_split_of box35053_9_gram1_checked box35053_9_gram4_checked

def box35053_9 : CoherenceTree 11 := .box box35053_9_gram0

theorem box35053_9_checked : box35053_9.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true := box35053_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
