module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part28.Row36609Data

/-! # Gram checks for row 36609 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36609_0_start : Option (Grid 11) :=
  some (angleStart row36609Pattern row36609Cuts (194217733930352, 194647598996347))

def box36609_0_gram0 : Tree 11 := .split 5 0xa2754073658250723270 3 5 (-94090350652408) (.split 1 0x5073 0 5 (90617524011820) (.close 37 0xa861a85181a6a186a1949143a1526152938165a8a286826565a2a891a896a19491439681938161989143938191439381914393819143938191439381918484316130a175317571202150) (.close 22 0x643064a7a4756043405154705410406364a7a4756430541040515470406364a7643076206053605240515370)) (.split 5 0x50418475a37554738753 0 5 (89725591329509) (.close 41 0x32a732a672858265a354a2738273a2638753543132703140532032a6a35470834053504365a25471a2515041803140313140712031a580755374a1747083a453405354718031403171203120321080752150) (.close 17 0x654242706540541064a740a7a063a4537643643054104210a0756083804360524051))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36609_0_gram0_checked : box36609_0_gram0.checkToFrom row36609Orientation.signs (fun _ => false) box36609_0_start = true := by
  decide +kernel

def box36609_0 : CoherenceTree 11 := .box box36609_0_gram0

theorem box36609_0_checked : box36609_0.withAngles row36609Pattern row36609Orientation.signs row36609Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true := box36609_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
