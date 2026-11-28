module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2371

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] 5 19 w = true :=
  ⟨unpackHints 5 15 76 [
      (7, 0x6008a71856a49101497a99d6408138b08a1ef930048b30909514f9c056008a71856a4910143d3c675b3d434b080b8ed819d6408159b08a228fa99d6408138b08a1ef8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] 5 22 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0xb19d4408138b08a1ed8049447d6e233229130da890e200d75cd91061c9008a71854bc10d1ed1a890e200d75cd91061d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 0, 5, 6, 4, 1] 8 255 w = true :=
  ⟨unpackHints 5 15 76 [
      (60, 0x1154408d77c59385e012215200d76add30db50115271854bc10d1ef101152408d77d1918593121d5200d75cd91062201156408d47c593862112215200d76add30db41221271817a288c9efd121d3200d55c596059b121d5200d75cd91062101196408d48cdcb8dac33ad4408138b08a1ed9121d5200d75cd91061f01156408d47c593862012215200d76add30db31221271817a288c9efe121d3200d55c596059a121d5200d75cd91062001196408d48cdcb8dab33ad4408138b08a1eda121d5200d75cd91061e33ad4408138b08a1edb01154408d77c59385e112215200d76add30db68d2cc1a664019cb13c8121d6200d35c59405a101152408d77d19185a1121d6200d35c5940594121d6200d55cd9105e101156408d47c593862201196408d48cdcb8db533ad5200535b5109ef1121d6200d35c5940593121d6200d55cd9105e001196408d48cdcb8dad510028da867224d92a6121d6200d55cd9105de12216510159b8cc071e0115282057a30ce87190115282057a30ce869012216510159b8cc074e12216510159b8cc07210115482052b30ce873612216510159b8cc069812216510159b8cc075112216510159b8cc07200115482052b30ce873412216510159b8cc069712216510159b8cc075012216510159b8cc071f0115282057a30ce87180115282057a30ce868f0115282057a30ce873d0115282057a30ce86c512216510159b8cc074412216510159b8cc074f12216510159b8cc07220115482052b30ce873512216510159b8cc069912216510159b8cc0752)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 0, 5, 6, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 5, 6, 4, 1] 8 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x122d3200d55c58f05be930048dea2429e78739930048dea2429e7873a01297408d27c58b85ad01257408d07d18b858e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 5, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 1, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 1, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 5, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 5, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2371
