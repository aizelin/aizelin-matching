/* Image pour le RTL : le harnais en bas (0), le code de l'appariement produit par le compilateur prouvé à 0x2000
   (superposé par mkimg.py), données à partir de 0x4000, pile en haut des 32 Kio de RAM. */
ENTRY(_start)
SECTIONS {
  . = 0;
  .text : { *(.text.init) *(.text*) }
  ASSERT(. <= 0x2000, "harnais trop grand")
  . = 0x4000;
  .rodata : { *(.rodata*) }
  .data : { *(.data*) }
  .bss : { *(.bss*) *(COMMON) }
  ASSERT(. <= 0x7000, "donnees trop grandes")
}
