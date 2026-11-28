module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1637

private def images : List Nat := [
  0xa3d56880834cd86b54488100b9b8cc5c2b770d202326753ed4880834cd865580462053ab8d0011c614ed06aea955c48810159b8cc04ecc891433be8805846728956c112a024813ef0595a7054488100b9b8cc1408034914bbd4d1400674915b308a88eb6626603396560296891433be48a0257791433b608902d5791433b6080110235a8b6be51950488100bbb8cc1208035e548bd4d01102351576be510110235e555b60f79e576c6820114948eb75c6660118f58eb76a666011d148ed55c6660118f48e755c6c60118f120c024a15badcd10248a1a0d2aeee00984540d34d5d79284881017ab8cc5480462057a38d048ed35c6860118fab8d0b900d9204ab3993480878d1422028c53ac71a6702028a932c71a62e92a97780834c586bc954780834c586b4954780834c586958488100bab8cc5010235a8d2be5181880155d69a58b7020614ecd2aea9a0880359534c58f120c0256169adcd9aef470d2023227010c2459955cdd1001023524b2b60f91840251168bd4d101067524b2b616011cca9a035de48101c6642c92aeb29280462057ab8d01a6b372ee0341a51014464a893bed0740d2b900da204a12154780919d9863399698811a288899e2f6d6c201149b9e4f6c68201149638d0a90179204a89e8f6cec20114902848810159b8cc12212b900bab8cc63ad3480878d14274195480879d9420104ab40cf6d11212006859559b88c99ed17a6a20118b9184025e917b50b0120ea88cb6de48758d0a900d9204a038d0a900d9204a98ea95c6c60118f0114cb18517d112102067224b2b6f48184025e547b50bb1840256127b50b10144649113be97908c025e154adcd02a92780834c58602e7570d20232271010455a0f3b65504954780834c58648e917cec40198b2014c752c919e322028a64ae919df0a48488100bbb8cc202cc72a8919e325484881015b38cc75593480878d94250184752c919e325484881017ab8cc03296891433be4875993480878d142754d0b900d9204a5300472055bc0d28beb651e602312389ed34be840094d550489100dbc0ce0394461851bd112a8e698aee4019cd5b6b780d2023a6703a16a88cb2b6487018455a7138d35a280462053bb8d03384025612bb50b9aef570d2023227b8e557a6240198b0504662893b391088e977a6640198b120c024a16aadcd12080351569c58f5500462053b38d00280462053ab8d054ad4780834c58648ed38aea4019cdaae7670d2023227aae7770d20232270304672895bc11254a97780834c58655196880834cdc6010c2459d56ae13a4956780834c58695c488100bab8cc048488100bab8cc0014464a8919df0,
  0x48d959ddca200d02023455df348ced2026a65e3548cefbd552780834c5863c68fb36440090b0122c55a6f38d35b5552780834c5863b68f946c201149a022a25df348ced0126e65eb138d2bbbd54880834cd86bbc489100bac0cc5440462055bb8d2a3c489100bbc0cc01206156f27b569050c243a055de4c53c4891017ac0cc0508ab41c71a59205544618517d9125caed80d2023aa70560eb88cb2b64854448a100dbc8ce04c46728976c11454596980834d5c603c489100bac0cc79e57a36040090b3388014592bd1491214403eccace27adc488100b9b8cc01288146f25b5e70124813ef0aada7a8e56825e40198b3b65783e82011491a6d19be860114d6188014692bbd495d67670d20232275de7570d202322755657780834c5869010235e15595afa188014592bbd4905257791433b6087188014d94bc5491be97926240198b95d54780834c58669e577d6040090b5544881013b38cc9028a242e919ded03acc991433c68879ed19b6840090bb9e8f8b6440090ba9e577b6040090bb022c2566f38d2b03944618538d9145beed90d20242a703a50b88cb2b688b188014d947c54933040255d2bc10b79e978b6440090b1388034114bc94d7026c25eb138d2b71880155968cd49120c0255d68cd8b05a8c891433be4803846828976c91455e92780834c58670206156f269569b01c614eb06956905552780834c5863304025e147c90b3408014d947d949]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2809892717980da7551b3dba260f4b1b3db915a96b15a95f2516e62516e5244f49233d341b3d371b3d362214aa2214a82108e82108f41fcf4b204d2c1fcf4916c80515a96c15a9600dcaed1edad60a31d11edad41d6cd51ceb230da7a31b3d6a0da7741b3d691a5aab19297018dad618dad717daab16c80415a96a15a95e14246813c98513c9840a4b420dcb1f09cb411206fc07892a1185be0dcbd4100aae0fb13e0da8a70e28f50da8600daa2d0c82480b94a90b94aa0b94ac0b94ad0694200694230a28f509a8a709a8a508a96a09a8f308a97109a8a608a96c09a8f408a97308a96b08a9720788e80788e20696af0696b20696e60696e805bd6a05bd6b05bdba05bdbc05bd3705bd38040e9d03965603979903979a0215d3010118000106),
      (15, 0x2514872513422516af2a08662516ae25142025141f244f4a244f4b291045204d271fcf4c204d29021478271799)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x49555d2108b421092221091e42cd802108d82214ab4847072fb6a3204d2f47dd6415a916469a7825140c42cdc6251489450de7412af3412af24438e825168a431f9c42cd952516b12516e72514224135184135170788b44000da3e4dc03e4dc63f1a783e4d803e4d903e4d951ed9a93d5d643c550e3b555d3a6f900788d807891e3938e81edac535b05138dad337cd2f35b6a337cd2e3683cc1b3db31b3d5f35b6a40101030c823e322af21edacd1d6cd6345ad333b12c322af3311f9c18dacd2fb05118dac518d9a915a91413c95a13c9590789222d83b10c824106948806948906940c0b94ab06942106942208a91408a91608a9150696b00696e70696b106968a30312c05bdbb2fb6a405bd5f05bdb32e80da2d82412d823e2c09ac2b8103),
      (17, 0x42cdc02514883235174ac9594e6f9042cd902516b02514214dc70737cd28204d2e4cd50e4b89ac1b3dbb15a9153235184ac95a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x4ac9842513432516b225142337cd2b37cd2c37cd2957147727179a0da7541b3dbc15a9722516e85448051b3d384ac98521092a2214ad2108e237cd2756bd3415a9730dcaec1edad755eb230da7a21b3d6b54480418dad453297015a9710694870b94a70b94a806941f09a86009a85e08a95e09a85f08a96008a95f0788f40696ae0696e505bd6905bdb905bd36528dc251a715078de32d82485008f30397984f8106)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (74, 0x6924686114ac66b13e0dcb416e90456d16560da8f409cbd40e31d109cb1f0da8f36c086609aa2d09a7746b8f4b6a8989692463692465692464692466692462692467691f9d25131214246266ae7a68b3491424640dcb1e67e8ab0dcbd366a86465ae8264b3490daa2c5b9452141f9d14246609cbd20fa86409cbd314246509cb1d09cb1e0dcbd20fae7a631c775a9312142467629c7750145209aa2c6114a96114a760a7155f8dc25ecf4a5d4d2b5c8e9d5b88f30da8a60da85f09caed09caec0da8a50da85e5a93425a934309a7a309a7a209a75509a754599478589477)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 9 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x740aae730dea720dea710de37005be6f05b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x7a0b727916ec769d69769d687916b7780b8d769d93769b27769d8f769d67769d8e769b24769d8d7788d0769d92769b26769d90769d91769b257500f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x8118cc8098d17db79a7db7a17db76c7f9c9c0215e40215e20215e17e140a0217717db7900215e379134a769c33021485769c2f769c2e769c2d7c9b37769c30769c31769c327ba7dd0215df0215de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x221833841db3841db222182e8708d2841db683170a841db5841db4841db8831709841db7868cf48596b68596eb841db9841dba83170b8280f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x8a9db31fce1e89becc89c21f02148102148227179d27179f7ba7737ba7688a9dba1b3eae1b3e251b3dda15a96f8ca1e495b47795b4768ca1e595b47894a1e6939eb59297099162397bcb178ab2c08a9db890e24018db2b18db508a9db48fe23989b4778ea1e67ba7fa7ba7be8a9db91b3ea81b3e1e1b3dd615a96d8d11fc0b94af0694248ca1e38ca1e208a96d8ca1e108a96f08a96e8b07080788e91185b87788d2868cf60b96cc0b97130b982e0b982f0b97140b96cd0b98330b98340696b30696e905bd9305bd0d05bdd58ab2bf8a9db705bea805be1e05bdd605bdd98ab2bd8a9db505beae05be2505bdda8a9db205be9f89b47805bdbd05bd398887c003979c03979b03979d03979f03979e0215d90215da0215d80101197500f8010126),
      (39, 0x9991db2516b32514248cbad295becc95becb02147f27179e0da7581b3dbd15a96e2516e995c21f1b3d39981310971f11971f127916eb22183492970a244e1e92970b1b3e9f2213637913487916b622182f2217142216cd960cf4960cf62214af2108e9244e1f8ab2be8a9db61fce221fce231fce20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 5 19 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (57, 0x2213622216cca511fc1fce211fce1f9cbad202148027179c7ba7721b3dd9a487c09ca1e1a1cb16a1cb179ca1e47ba7f91b3dd59ca1e20b93620b9363a391dba1a7e5a1a7f9a1a7faa1a772a1a7739ca1e5a2a7589a94809a94819a947f9a95d60215d79a95d82217138432be27179b8432bd8432c08432bf859348a1a7bea1a7689a94829f9f11a093109f9f129e9eb59d05b87ba7e51b3d0d1b3d939ca1e39b07080215d69a95da9a95d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xac91e5ac91e6ab91e60215db021770aa0d10a9140ba89134a78ceca6059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x7f9d447f9d45b81d46ba1c6d7f9e517db7917f9d47b51b38b06668b81c9eb9b7617dd192b9b7737c9b387db7737db7617f9c9eb9b791b81d45b81d47b710e0b51daeb655e6b04158b51d9d780b8eb0668db4d5e6b041a3b35bbdb2e083b1dbbdb0416daf8b8e7c9d9d7c9daeaec16daec1a3aec158ad0166)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xb81d44bc90e0b81e51bb9c6d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0xbd1b26bd1b27bd1b25bd1d928708d0bd1d93bd1d69bd1d91bd1b24bd1d8ebd1d67bd1d90af8b8d8596b78596ecbd1d8dbd1d8fbd1d688280f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 5 27 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xbe18ccb81c9cb9b76cb9b7a19a95df9a95e1a1a7dd9a95deb51b37bd1c33bd1c32bd1c31bd1c2ebd1c3085934abd1c2dbd1c2f9a9485b9b79ab9b7909a95e29a95e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xc198d19a95e4c08b729a9771bf940a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xc50d10c40cecc31134c2940bba1c6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1637
