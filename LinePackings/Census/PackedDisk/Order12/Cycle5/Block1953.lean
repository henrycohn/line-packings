module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1953

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 8, 4, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (19, 0x80906059d4511939b1c555f2b80834c586924580906059d4511939b21a804c246d2429e7b6a153e34b80834cd86998ba804c246d2429e7b6a063aa6810179204aca6b542a241013b38cc1237542a241013b38cc120175aa68100d9204aca0275aa68100d9204ac9ff74d2cb00878d1424a19819c204916611544caf942e24100bab8cc12765328022053b38d0bbef92a8022051b30ce926e542a241013b38cc12479081443eec22a271d649081443eec22a271d5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x7aa8022053b30d099917aa8022053b30d09962599c205616611120df798086131d4522163c0598086131d452216279d82a4022057a30ce92ad599c205616611120dfa8808615192521d61250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (47, 0x80906059d4511939d867090605e9251191969380906059d4511939d8a756e68100d9204aca7a64534b80835cdc6e368a804e24ec853227eecb542a241013b38cc1248756e68100d9204aca7b54ae24100dac0ce3bea756e68100d9204aca1962636980877d1424a6b890166266233aab4caf542c241013a38cc12458901453ee61224d9b1c8901453ee61224d9b217aa4022057a30d098d87aa4022057a30d098d97aa4022057a30d098db82a4022057a30ce924c82a4022057a30ce924982a4022057a30ce924a999c0159958208a8df86890605612511d6bbec599c205616611120df66890605612511d6bbf0999c0159958208a8df798086159cc522153be73004e25608532d3e4ef510166468233a694a617090604ed0511949239419c205e506115445f67090604ed051194930b419c205e506115446b87198205616511120aac7198205616511120a97b198204dd451110061a732c0240d3a284849ee732c0240d3a284849e63004e25608532d3e4f1510166468233a694a6280906055d251196997180906055d25119696c4819c204916611544aeb4094605612611d6e40580906055d2511969af7819c204916611544ae85100c74ec2342a95a82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 8, 4, 0, 6, 3, 0, 4, 1] 5 22 w = true :=
  ⟨unpackHints 5 15 76 [
      (15, 0x7aa4022057a30d098de90906041d45119696e27aa4022057a30d099637aa4022057a30d098da3004c24dd042a97998d6008614692521d611ff419c205e506115445f57198205616511120a8fb198204dd451110061b3004c24dd042a97a7ab3004c24dd042a97998f6008614dd45221618e180906055d2511969358819c204916611544ae74094605612611d6e402)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 8, 4, 0, 6, 3, 0, 4, 1] 11 2047 w = true :=
  ⟨unpackHints 5 15 76 [
      (9, 0x53ee022053a30d0995853ee022053ab0d09a7282053b36a033965930253ee022053a30d0995553ea022057930d098d553ea241013b40cc18d753ee022053a30d0990253ee022053a30d0996553ee022053a30d09957)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 6, 3, 0, 4, 1] 11 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 3, 0, 4, 1] 9 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 4, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 6, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 3, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 6, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 4, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 4, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 6, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1953
