ENTRY(_start)
SECTIONS {
  . = 0x0;
  .text : { *(.text.init) *(.text*) *(.rodata*) }
  . = ALIGN(4);
  .blob : { *(.blob) }
  . = ALIGN(0x1000);
  .data : { *(.data*) }
  .bss : { *(.bss*) *(COMMON) }
  . = 0x10000;
  .outbuf (NOLOAD) : { *(.outbuf) }
  _stack_top = 0x1FFF0;
}
