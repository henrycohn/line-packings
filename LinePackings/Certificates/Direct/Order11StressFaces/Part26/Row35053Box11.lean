module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_11_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (198946249656300, 199376114722296))

private def box35053_11_grid1 :=
  splitChild? row35053Orientation.signs box35053_11_start 3 0x321091402130 3 10 (-102504635349275) false

private def box35053_11_grid2 :=
  splitChild? row35053Orientation.signs box35053_11_grid1 1 0x73a8 1 10 (70786867309644) false

private def box35053_11_grid3 :=
  splitChild? row35053Orientation.signs box35053_11_grid2 1 0x7184 3 10 (-150940375035786) false

def box35053_11_gram3 : Tree 11 := .split 2 0x809398a3 1 10 (35270968044457) (.split 51 0x60a9a64064106072613060a97653607270a1a64084a775a471a4a0837653607280a170a1a78175a471a4a083765380a1a78173a875a471a4a083a78171a480a1a78171a4a083a78171a480a1a78171a4a08375a180a1a78171a4a083a78171a454a1a781a031 3 10 (-175158244879041) (.close 12 0x764164a06130762060a9a083a653607280a170a1a0317620) (.close 19 0x806480636072706270a1863164906130641086a963a960a998a376a3a083a673738161307620)) (.split 5 0xa0518051504185a154a1 3 10 (-175158244879041) (.close 1 0xa031) (.split 7 0x718484a1a49086a998a3a083a653 1 10 (53028917677050) (.close 20 0x706270a1a781768161a571a4609486537653645354a140a1a781a49073a875a471a485a1a781a051) (.close 37 0xa485847575a485747563a781762073a875a471a470a4609464536072706285a154a1a78171a470a46094718481937653645384a14031a490531073a875a491a354a143a150a1a781a051)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_11_gram3_checked : box35053_11_gram3.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_grid3 = true := by
  decide +kernel

private def box35053_11_grid4 :=
  splitChild? row35053Orientation.signs box35053_11_grid2 1 0x7184 3 10 (-150940375035786) true

def box35053_11_gram4 : Tree 11 := .split 1 0xa083 1 10 (35270968044457) (.close 27 0x40966094607270a164a071a476a3607273a170a1a78171a476a3a64373a140a1a781a03171a4a04343a1a78143a871a484a1a781a051) (.split 9 0xa05454a1a490a083a0518051504185a154a1 3 10 (-126722505192531) (.split 64 0x71a470a490837653a78173a875a471a4609480a3a781a49071a4a054a781a49071a4a054a781a49071a4a0549083645354a1a781a49071a4a05480a3908354a1a781a49071a4a05480a3908354a1a781a4907184a05480a3908384a154a1a490a05480a3908354a1a490a05480a354a1a490a054908354a1a49098a380a3a083 1 10 (53028917677050) (.close 16 0x6140613040966094908364536072706254a180a170a140a1a781a051a031a490) (.close 7 0x6150613060946453607254a150a1)) (.close 2 0x10a3a031))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_11_gram4_checked : box35053_11_gram4.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_grid4 = true := by
  decide +kernel

def box35053_11_gram2 : Tree 11 := .split 1 0x7184 3 10 (-150940375035786) box35053_11_gram3 box35053_11_gram4

private theorem box35053_11_gram2_checked : box35053_11_gram2.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_grid2 = true :=
  Tree.checkToFrom_split_of box35053_11_gram3_checked box35053_11_gram4_checked

private def box35053_11_grid5 :=
  splitChild? row35053Orientation.signs box35053_11_grid1 1 0x73a8 1 10 (70786867309644) true

def box35053_11_gram5 : Tree 11 := .split 8 0xa051a18550a485a154a1a051a185a041 3 10 (-146659482945226) (.close 1 0xa031) (.split 3 0x75a450a498a3 1 10 (106190082300167) (.split 24 0x9083a784a05480a354a1a49073a875a4a05454a1a781a49071a450a4a054a08354a1a490805485a184a154a1a781a051 3 10 (-124582059147251) (.close 71 0x706276327631603160212130321063a973a861a5326570a4a7847184a754a0548193a6836153753284a154a1862191a0a49021508620752053105210321073a875a470a450a46094a784a05481935263645354a1a781826191a0a49082302130321061a532659083a65386536153403121505310521086a985a471a450a4a05498a380a3a083a65354a143a1a490) (.close 36 0x762070a46094a784a05476a354a38493908360727062a781403164a0a490813063a943a864a543a553a470a460a4a7847354a05498a376a354a390a380a3a083a653403143a0a490)) (.close 39 0x327573655274735475a375635263a7537632753254a13261425032502150a14076207520a3105310521061a575a470a450a46094a7847354a054645384a154a143a150a140a1a691a451a051a041))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_11_gram5_checked : box35053_11_gram5.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_grid5 = true := by
  decide +kernel

def box35053_11_gram1 : Tree 11 := .split 1 0x73a8 1 10 (70786867309644) box35053_11_gram2 box35053_11_gram5

private theorem box35053_11_gram1_checked : box35053_11_gram1.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_grid1 = true :=
  Tree.checkToFrom_split_of box35053_11_gram2_checked box35053_11_gram5_checked

private def box35053_11_grid6 :=
  splitChild? row35053Orientation.signs box35053_11_start 3 0x321091402130 3 10 (-102504635349275) true

def box35053_11_gram6 : Tree 11 := .close 9 0x605454a3649363a943a843a6a39664a3a653

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_11_gram6_checked : box35053_11_gram6.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_grid6 = true := by
  decide +kernel

def box35053_11_gram0 : Tree 11 := .split 3 0x321091402130 3 10 (-102504635349275) box35053_11_gram1 box35053_11_gram6

private theorem box35053_11_gram0_checked : box35053_11_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_11_start = true :=
  Tree.checkToFrom_split_of box35053_11_gram1_checked box35053_11_gram6_checked

def box35053_11 : CoherenceTree 11 := .box box35053_11_gram0

theorem box35053_11_checked : box35053_11.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true := box35053_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
